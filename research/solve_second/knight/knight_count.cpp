// Exact second counter for knight-mate positions in V0 (work item S4-1).
// Uses exact 256-bit unsigned integer arithmetic (UInt256).
// Written independently from the written specification of V0
// (research/lower/REPORT.md, research/check_lower/REPORT.md,
// research/solve/REPORT.md) and the box definitions in boxes.py.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

struct UInt256 {
    uint64_t w[4]{0, 0, 0, 0};

    constexpr UInt256() = default;
    constexpr explicit UInt256(uint64_t v) : w{v, 0, 0, 0} {}

    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }

    bool operator==(const UInt256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    bool operator!=(const UInt256& o) const { return !(*this == o); }
    bool operator<(const UInt256& o) const {
        for (int i = 3; i >= 0; --i) {
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        }
        return false;
    }
    bool operator>=(const UInt256& o) const { return !(*this < o); }

    UInt256& operator+=(const UInt256& o) {
        unsigned __int128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            unsigned __int128 s = static_cast<unsigned __int128>(w[i]) + o.w[i] + carry;
            w[i] = static_cast<uint64_t>(s);
            carry = s >> 64;
        }
        if (carry != 0) throw std::overflow_error("UInt256 addition overflow");
        return *this;
    }

    UInt256 operator+(const UInt256& o) const {
        UInt256 r = *this;
        r += o;
        return r;
    }

    UInt256 operator-(const UInt256& o) const {
        if (*this < o) throw std::underflow_error("UInt256 subtraction underflow");
        UInt256 r;
        unsigned __int128 borrow = 0;
        for (int i = 0; i < 4; ++i) {
            unsigned __int128 lhs = w[i];
            unsigned __int128 rhs = static_cast<unsigned __int128>(o.w[i]) + borrow;
            if (lhs >= rhs) {
                r.w[i] = static_cast<uint64_t>(lhs - rhs);
                borrow = 0;
            } else {
                r.w[i] = static_cast<uint64_t>((static_cast<unsigned __int128>(1) << 64) + lhs - rhs);
                borrow = 1;
            }
        }
        return r;
    }

    UInt256 operator*(const UInt256& o) const {
        uint64_t prod[8]{0, 0, 0, 0, 0, 0, 0, 0};
        for (int i = 0; i < 4; ++i) {
            if (w[i] == 0) continue;
            unsigned __int128 carry = 0;
            for (int j = 0; j < 4; ++j) {
                unsigned __int128 cur = static_cast<unsigned __int128>(w[i]) * o.w[j] + prod[i + j] + carry;
                prod[i + j] = static_cast<uint64_t>(cur);
                carry = cur >> 64;
            }
            int k = i + 4;
            while (carry > 0 && k < 8) {
                unsigned __int128 cur = static_cast<unsigned __int128>(prod[k]) + carry;
                prod[k] = static_cast<uint64_t>(cur);
                carry = cur >> 64;
                ++k;
            }
            if (carry != 0) throw std::overflow_error("UInt256 multiplication overflow");
        }
        if ((prod[4] | prod[5] | prod[6] | prod[7]) != 0) {
            throw std::overflow_error("UInt256 multiplication overflow");
        }
        UInt256 r;
        for (int i = 0; i < 4; ++i) r.w[i] = prod[i];
        return r;
    }

    static UInt256 from_dec(const std::string& s) {
        UInt256 r(0);
        UInt256 ten(10);
        for (char c : s) {
            if (c < '0' || c > '9') throw std::invalid_argument("Invalid digit in UInt256::from_dec");
            r = r * ten + UInt256(static_cast<uint64_t>(c - '0'));
        }
        return r;
    }

    std::string to_string() const {
        if (is_zero()) return "0";
        UInt256 cur = *this;
        std::string out;
        while (!cur.is_zero()) {
            unsigned __int128 rem = 0;
            for (int i = 3; i >= 0; --i) {
                unsigned __int128 limb = (rem << 64) | cur.w[i];
                cur.w[i] = static_cast<uint64_t>(limb / 10);
                rem = limb % 10;
            }
            out.push_back(static_cast<char>('0' + static_cast<int>(rem)));
        }
        std::reverse(out.begin(), out.end());
        return out;
    }
};

// Piece bitmasks matching boxes.py:
// '.':1, 'N':4, 'B':8, 'R':16, 'Q':32, 'K':64, 'n':256, 'b':512, 'r':1024, 'q':2048, 'k':4096
constexpr uint16_t BIT_EMPTY = 1;
constexpr uint16_t BIT_WN = 4;
constexpr uint16_t BIT_WB = 8;
constexpr uint16_t BIT_WR = 16;
constexpr uint16_t BIT_WQ = 32;
constexpr uint16_t BIT_WK = 64;
constexpr uint16_t BIT_BN = 256;
constexpr uint16_t BIT_BB = 512;
constexpr uint16_t BIT_BR = 1024;
constexpr uint16_t BIT_BQ = 2048;
constexpr uint16_t BIT_BK = 4096;
constexpr uint16_t MASK_ALL = BIT_EMPTY | BIT_WN | BIT_WB | BIT_WR | BIT_WQ |
                              BIT_BN | BIT_BB | BIT_BR | BIT_BQ;

uint16_t char_bit(char c) {
    switch (c) {
        case '.': return BIT_EMPTY;
        case 'N': return BIT_WN;
        case 'B': return BIT_WB;
        case 'R': return BIT_WR;
        case 'Q': return BIT_WQ;
        case 'K': return BIT_WK;
        case 'n': return BIT_BN;
        case 'b': return BIT_BB;
        case 'r': return BIT_BR;
        case 'q': return BIT_BQ;
        case 'k': return BIT_BK;
        default: throw std::invalid_argument("Unknown piece char");
    }
}

uint16_t mask_of(const std::string& s) {
    uint16_t m = 0;
    for (char c : s) m |= char_bit(c);
    return m;
}

uint16_t mask_no(const std::string& s) {
    return static_cast<uint16_t>(MASK_ALL & ~mask_of(s));
}

int sq(const std::string& name) {
    assert(name.size() == 2);
    int f = name[0] - 'a';
    int r = name[1] - '1';
    assert(0 <= f && f < 8 && 0 <= r && r < 8);
    return 8 * r + f;
}

bool is_dark_sq(int s) {
    return (((s % 8) + (s / 8)) % 2) == 0;
}

struct Box {
    char kind;  // 'A' (mate on c7) or 'B' (mate on b6)
    int src;
    int dst;
    std::array<uint16_t, 64> m;
};

using ConstraintMap = std::vector<std::pair<int, uint16_t>>;

std::vector<ConstraintMap> make_rays(const std::vector<std::string>& sqs,
                                     const std::string& bad,
                                     bool closed) {
    std::vector<ConstraintMap> out;
    for (size_t k = 0; k < sqs.size(); ++k) {
        ConstraintMap d;
        for (size_t j = 0; j < k; ++j) d.emplace_back(sq(sqs[j]), BIT_EMPTY);
        d.emplace_back(sq(sqs[k]), mask_no("." + bad));
        out.push_back(std::move(d));
    }
    if (!closed) {
        ConstraintMap d;
        for (const auto& s : sqs) d.emplace_back(sq(s), BIT_EMPTY);
        out.push_back(std::move(d));
    }
    return out;
}

std::array<uint16_t, 64> merge_maps(std::initializer_list<ConstraintMap> maps) {
    std::array<uint16_t, 64> r;
    r.fill(MASK_ALL);
    r[sq("a1")] = BIT_WK;
    r[sq("a8")] = BIT_BK;
    for (const auto& mp : maps) {
        for (auto [s, v] : mp) {
            r[s] = static_cast<uint16_t>(r[s] & v);
        }
    }
    return r;
}

bool box_nonempty(const std::array<uint16_t, 64>& m) {
    for (uint16_t v : m) {
        if (v == 0) return false;
    }
    return true;
}

// Generate the 928 boxes defined by boxes.py.
std::vector<Box> generate_boxes() {
    std::vector<Box> B;
    const ConstraintMap V0_local = {
        {sq("b1"), mask_of("NBRQnb")},
        {sq("a2"), mask_of("NBRQnb")},
        {sq("b2"), mask_of("NBRQnr")},
        {sq("b3"), mask_no("n")},
        {sq("c2"), mask_no("n")},
    };
    const std::vector<std::string> SA = {"a6", "e8", "e6", "d5", "b5"};
    const std::vector<std::string> SB = {"a4", "c4", "d5", "d7", "c8"};

    // Family A: knight mate on c7.
    ConstraintMap baseA = V0_local;
    baseA.emplace_back(sq("b8"), mask_of("rn"));
    baseA.emplace_back(sq("a7"), mask_of("qrbn"));
    baseA.emplace_back(sq("b7"), mask_of("bn"));
    baseA.emplace_back(sq("c7"), mask_of(".qrbn"));
    baseA.emplace_back(sq("c8"), mask_no("qr"));
    baseA.emplace_back(sq("d8"), mask_no("qb"));
    baseA.emplace_back(sq("b6"), mask_no("N"));
    for (const auto& s : SA) baseA.emplace_back(sq(s), mask_no("n"));

    auto raysA_c = make_rays({"c6", "c5", "c4", "c3", "c2", "c1"}, "qr", false);
    auto raysA_r = make_rays({"d7", "e7"}, "qr", true);
    auto raysA_d = make_rays({"d6", "e5"}, "qb", true);
    auto raysA_e = make_rays({"b6"}, "qb", true);
    raysA_e.push_back({{sq("b6"), BIT_EMPTY}, {sq("a5"), mask_no("qb")}});

    for (size_t src = 0; src < 5; ++src) {
        ConstraintMap S;
        for (size_t j = 0; j < src; ++j) S.emplace_back(sq(SA[j]), mask_no("Nn"));
        S.emplace_back(sq(SA[src]), mask_of("N"));
        for (const auto& c : raysA_c) {
            for (const auto& r : raysA_r) {
                for (const auto& d : raysA_d) {
                    for (const auto& e : raysA_e) {
                        auto m = merge_maps({baseA, S, c, r, d, e});
                        if (box_nonempty(m)) {
                            B.push_back(Box{'A', sq(SA[src]), sq("c7"), m});
                        }
                    }
                }
            }
        }
    }

    // Family B: knight mate on b6.
    ConstraintMap baseB = V0_local;
    baseB.emplace_back(sq("a7"), mask_of("rn"));
    baseB.emplace_back(sq("b7"), mask_of("bn"));
    baseB.emplace_back(sq("b6"), mask_of(".qrbn"));
    baseB.emplace_back(sq("c7"), mask_no("N"));
    baseB.emplace_back(sq("a5"), mask_no("qb"));
    baseB.emplace_back(sq("a6"), mask_no("qr"));
    for (const auto& s : SB) baseB.emplace_back(sq(s), mask_no("n"));

    auto raysB_f = make_rays({"b5", "b4", "b3"}, "qr", true);
    raysB_f.push_back({{sq("b5"), BIT_EMPTY},
                       {sq("b4"), BIT_EMPTY},
                       {sq("b3"), BIT_EMPTY},
                       {sq("b2"), mask_of("NBRQn")}});
    auto raysB_r = make_rays({"c6", "d6", "e6"}, "qr", true);
    auto raysB_d = make_rays({"c5", "d4", "e3"}, "qb", true);
    auto raysB_e = make_rays({"c7"}, "qb", true);
    raysB_e.push_back({{sq("c7"), BIT_EMPTY}, {sq("d8"), mask_no("qb")}});

    for (int cs = 0; cs < 2; ++cs) {
        ConstraintMap K;
        if (cs == 0) {
            K.emplace_back(sq("b8"), mask_of("qb"));
        } else {
            K.emplace_back(sq("b8"), mask_of("rn"));
            for (const auto& s : SA) K.emplace_back(sq(s), mask_no("N"));
        }
        for (size_t src = 0; src < 5; ++src) {
            ConstraintMap S;
            for (size_t j = 0; j < src; ++j) S.emplace_back(sq(SB[j]), mask_no("Nn"));
            S.emplace_back(sq(SB[src]), mask_of("N"));
            for (const auto& f : raysB_f) {
                for (const auto& r : raysB_r) {
                    for (const auto& d : raysB_d) {
                        for (const auto& e : raysB_e) {
                            auto m = merge_maps({baseB, K, S, f, r, d, e});
                            if (box_nonempty(m)) {
                                B.push_back(Box{'B', sq(SB[src]), sq("b6"), m});
                            }
                        }
                    }
                }
            }
        }
    }
    return B;
}

std::vector<Box> read_boxes_stdin() {
    std::vector<Box> B;
    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        Box bx{};
        if (!(iss >> bx.kind >> bx.src >> bx.dst)) continue;
        for (int i = 0; i < 64; ++i) {
            std::string hx;
            if (!(iss >> hx)) throw std::runtime_error("Malformed box line on stdin");
            bx.m[i] = static_cast<uint16_t>(std::stoul(hx, nullptr, 16));
        }
        B.push_back(bx);
    }
    return B;
}

// Parameters for Class F + V0 window counting, parameterized so the exact same
// DP + FreeTable engine can be tested against exhaustive board-by-board brute
// force on miniature parameters before running on the 64-square board.
struct ModelParams {
    int min_w;         // 11 (since nw = 1 + w in 12..16)
    int max_w;         // 15
    int tot_nonking;   // 26 (since total men = 28 = 2 kings + 26)
    int min_q;         // 1
    int min_r;         // 2
    int min_n;         // 2
    int min_b_col;     // 1 (at least 1 bishop per side per square colour)
    int max_b_col;     // 4 (at most 4 bishops of both sides together per square colour)
    int w1_dark;       // 6 (f1-h4 dark squares)
    int w1_light;      // 6 (f1-h4 light squares)
    int w2_dark;       // 6 (f5-h8 dark squares)
    int w2_light;      // 6 (f5-h8 light squares)
    int r_dark;        // 2 (remaining unconstrained dark squares outside S_spec)
    int r_light;       // 4 (remaining unconstrained light squares outside S_spec)
    int win_max_men;   // 5
    int win_max_bish;  // 3
    bool two_windows;  // false: f1-h4 only (solve/REPORT.md); true: f1-h4 or f5-h8 (full V0)
};

class ExactCounter {
public:
    explicit ExactCounter(const ModelParams& p) : p_(p) {
        init_binomials();
        init_state_tables();
        init_ways_qrn();
        build_free_table();
    }

    uint32_t total_states() const { return total_states_; }

    // Count completions for a list of special squares (outside W1, W2, R):
    // - tw_pairs: 3 pairs (inner, behind) for White tempo (or 1+ pairs in mini test),
    //   each entry is (sq_u_mask, u_is_dark, tempo_u_mask, sq_v_mask, v_is_dark)
    // - tb_pairs: pairs for Black tempo
    // - other_sqs: remaining special squares (mask, is_dark)
    struct TempoPairSpec {
        uint16_t mask_u;
        bool dark_u;
        uint16_t tempo_piece_mask;  // e.g. Q|R or Q|B
        uint16_t mask_v;
        bool dark_v;
    };

    struct SqSpec {
        uint16_t mask;
        bool dark;
    };

    struct StateEntry {
        uint32_t st;
        uint16_t wb;
        uint8_t bd;
        uint8_t bl;
        uint8_t dw;
        uint8_t db;
        UInt256 ways;
    };

    using StateVec = std::vector<StateEntry>;

    StateVec initial_vec() const {
        return {StateEntry{encode_state(0, 0, 0, 0, 0), 0, 0, 0, 0, 0, UInt256(1)}};
    }

    StateVec step_tempo_vec(const StateVec& start,
                            const std::vector<TempoPairSpec>& pairs) const {
        return run_tempo_pairs(start, pairs);
    }

    StateVec step_sq_vec(const StateVec& cur, SqSpec s) const {
        if (cur.empty() || s.mask == 0) return {};
        ++stamp_gen_;
        StateVec nxt;
        int opts[9];
        int n_opts = list_pieces(s.mask, opts);
        nxt.reserve(cur.size());
        for (const auto& e : cur) {
            for (int i = 0; i < n_opts; ++i) {
                StateEntry ne;
                if (!step_entry(e, opts[i], s.dark, ne)) continue;
                if (stamp_[ne.st] != stamp_gen_) {
                    stamp_[ne.st] = stamp_gen_;
                    pos_[ne.st] = static_cast<uint32_t>(nxt.size());
                    ne.ways = e.ways;
                    nxt.push_back(ne);
                } else {
                    nxt[pos_[ne.st]].ways += e.ways;
                }
            }
        }
        return nxt;
    }

    void merge_into(StateVec& dst, const StateVec& add) const {
        if (add.empty()) return;
        if (dst.empty()) {
            dst = add;
            return;
        }
        ++stamp_gen_;
        for (size_t i = 0; i < dst.size(); ++i) {
            stamp_[dst[i].st] = stamp_gen_;
            pos_[dst[i].st] = static_cast<uint32_t>(i);
        }
        for (const auto& e : add) {
            if (stamp_[e.st] != stamp_gen_) {
                stamp_[e.st] = stamp_gen_;
                pos_[e.st] = static_cast<uint32_t>(dst.size());
                dst.push_back(e);
            } else {
                dst[pos_[e.st]].ways += e.ways;
            }
        }
    }

    UInt256 dot_free(const StateVec& cur) const {
        UInt256 total(0);
        for (const auto& e : cur) {
            const UInt256& fw = free_table_[e.st];
            if (!fw.is_zero()) {
                total += e.ways * fw;
            }
        }
        return total;
    }

    UInt256 count_special(const std::vector<TempoPairSpec>& tw_pairs,
                          const std::vector<TempoPairSpec>& tb_pairs,
                          std::vector<SqSpec> other_sqs) const {
        for (const auto& tp : tw_pairs) {
            if (tp.mask_u == 0 || tp.mask_v == 0) return UInt256(0);
        }
        for (const auto& tp : tb_pairs) {
            if (tp.mask_u == 0 || tp.mask_v == 0) return UInt256(0);
        }
        for (const auto& s : other_sqs) {
            if (s.mask == 0) return UInt256(0);
        }

        std::vector<SqSpec> forced;
        std::vector<SqSpec> branch;
        for (const auto& s : other_sqs) {
            if ((s.mask & (s.mask - 1)) == 0) {
                forced.push_back(s);
            } else {
                branch.push_back(s);
            }
        }
        std::sort(branch.begin(), branch.end(), [](const SqSpec& a, const SqSpec& b) {
            int pa = __builtin_popcount(a.mask);
            int pb = __builtin_popcount(b.mask);
            if (pa != pb) return pa < pb;
            return a.dark > b.dark;
        });

        StateEntry init_e{encode_state(0, 0, 0, 0, 0), 0, 0, 0, 0, 0, UInt256(1)};
        for (const auto& s : forced) {
            int p_idx = single_piece_index(s.mask);
            StateEntry ne;
            if (!step_entry(init_e, p_idx, s.dark, ne)) return UInt256(0);
            ne.ways = UInt256(1);
            init_e = ne;
        }

        StateVec cur{init_e};
        cur = run_tempo_pairs(cur, tw_pairs);
        if (cur.empty()) return UInt256(0);

        cur = run_tempo_pairs(cur, tb_pairs);
        if (cur.empty()) return UInt256(0);

        for (const auto& s : branch) {
            cur = step_sq_vec(cur, s);
            if (cur.empty()) return UInt256(0);
        }
        return dot_free(cur);
    }

private:
    static constexpr uint16_t PIECE_BITS[9] = {
        BIT_EMPTY, BIT_WQ, BIT_WR, BIT_WN, BIT_WB, BIT_BQ, BIT_BR, BIT_BN, BIT_BB
    };

    static int list_pieces(uint16_t mask, int out[9]) {
        int n = 0;
        for (int i = 0; i < 9; ++i) {
            if (mask & PIECE_BITS[i]) out[n++] = i;
        }
        return n;
    }

    static int single_piece_index(uint16_t mask) {
        for (int i = 0; i < 9; ++i) {
            if (mask == PIECE_BITS[i]) return i;
        }
        throw std::logic_error("Expected single piece bit");
    }

    ModelParams p_;
    std::array<std::array<UInt256, 65>, 65> C_{};

    int max_side_{0};
    int max_single_b_{0};
    int n_wb_{0};
    int n_bish_{0};
    int n_def_{0};
    uint32_t total_states_{0};

    std::vector<int> wb_to_idx_;
    std::vector<std::pair<int, int>> idx_to_wb_;
    std::vector<int> bish_to_idx_;
    std::vector<std::pair<int, int>> idx_to_bish_;

    std::vector<std::array<int, 2>> wb_add_side_;
    std::vector<std::array<int, 2>> bish_add_side_;
    std::vector<std::array<int, 3>> def_add_kind_;

    std::vector<std::vector<UInt256>> ways_qrn_;
    std::vector<UInt256> free_table_;

    mutable uint32_t stamp_gen_{1};
    mutable std::vector<uint32_t> stamp_;
    mutable std::vector<uint32_t> pos_;
    mutable uint32_t tstamp_gen_{1};
    mutable std::vector<uint32_t> tstamp_;
    mutable std::vector<uint32_t> tpos_;

    void init_binomials() {
        for (int n = 0; n <= 64; ++n) {
            C_[n][0] = UInt256(1);
            for (int k = 1; k <= n; ++k) {
                C_[n][k] = C_[n - 1][k - 1] + C_[n - 1][k];
            }
        }
    }

    int encode_def(int q, int r, int n) const {
        return (q * (p_.min_r + 1) + r) * (p_.min_n + 1) + n;
    }

    void init_state_tables() {
        max_side_ = p_.max_w;
        int stride_wb = max_side_ + 1;
        wb_to_idx_.assign(stride_wb * stride_wb, -1);
        for (int w = 0; w <= max_side_; ++w) {
            for (int b = 0; b <= max_side_; ++b) {
                if (w + b <= p_.tot_nonking) {
                    wb_to_idx_[w * stride_wb + b] = static_cast<int>(idx_to_wb_.size());
                    idx_to_wb_.emplace_back(w, b);
                }
            }
        }
        n_wb_ = static_cast<int>(idx_to_wb_.size());

        wb_add_side_.resize(n_wb_);
        for (int i = 0; i < n_wb_; ++i) {
            auto [w, b] = idx_to_wb_[i];
            wb_add_side_[i][0] = (w + 1 <= max_side_ && w + 1 + b <= p_.tot_nonking)
                                     ? wb_to_idx_[(w + 1) * stride_wb + b]
                                     : -1;
            wb_add_side_[i][1] = (b + 1 <= max_side_ && w + b + 1 <= p_.tot_nonking)
                                     ? wb_to_idx_[w * stride_wb + (b + 1)]
                                     : -1;
        }

        max_single_b_ = p_.max_b_col - p_.min_b_col;
        int stride_b = max_single_b_ + 1;
        bish_to_idx_.assign(stride_b * stride_b, -1);
        for (int bw = 0; bw <= max_single_b_; ++bw) {
            for (int bb = 0; bb <= max_single_b_; ++bb) {
                if (bw + bb <= p_.max_b_col) {
                    bish_to_idx_[bw * stride_b + bb] = static_cast<int>(idx_to_bish_.size());
                    idx_to_bish_.emplace_back(bw, bb);
                }
            }
        }
        n_bish_ = static_cast<int>(idx_to_bish_.size());

        bish_add_side_.resize(n_bish_);
        for (int i = 0; i < n_bish_; ++i) {
            auto [bw, bb] = idx_to_bish_[i];
            bish_add_side_[i][0] = (bw + 1 <= max_single_b_ && bw + 1 + bb <= p_.max_b_col)
                                       ? bish_to_idx_[(bw + 1) * stride_b + bb]
                                       : -1;
            bish_add_side_[i][1] = (bb + 1 <= max_single_b_ && bw + bb + 1 <= p_.max_b_col)
                                       ? bish_to_idx_[bw * stride_b + (bb + 1)]
                                       : -1;
        }

        n_def_ = (p_.min_q + 1) * (p_.min_r + 1) * (p_.min_n + 1);
        def_add_kind_.resize(n_def_);
        for (int q = 0; q <= p_.min_q; ++q) {
            for (int r = 0; r <= p_.min_r; ++r) {
                for (int n = 0; n <= p_.min_n; ++n) {
                    int id = encode_def(q, r, n);
                    def_add_kind_[id][0] = encode_def(std::min(p_.min_q, q + 1), r, n);
                    def_add_kind_[id][1] = encode_def(q, std::min(p_.min_r, r + 1), n);
                    def_add_kind_[id][2] = encode_def(q, r, std::min(p_.min_n, n + 1));
                }
            }
        }

        total_states_ = static_cast<uint32_t>(n_wb_) * n_bish_ * n_bish_ * n_def_ * n_def_;
        stamp_.assign(total_states_, 0);
        pos_.assign(total_states_, 0);
        tstamp_.assign(total_states_ * 2, 0);
        tpos_.assign(total_states_ * 2, 0);
    }

    uint32_t encode_state(int wb, int bd, int bl, int dw, int db) const {
        return (((static_cast<uint32_t>(wb) * n_bish_ + bd) * n_bish_ + bl) * n_def_ + dw) * n_def_ + db;
    }

    void decode_prefix(uint32_t prefix, int& wb, int& bd, int& bl) const {
        bl = static_cast<int>(prefix % n_bish_);
        prefix /= n_bish_;
        bd = static_cast<int>(prefix % n_bish_);
        wb = static_cast<int>(prefix / n_bish_);
    }

    bool step_entry(const StateEntry& e, int piece_idx, bool dark, StateEntry& out) const {
        if (piece_idx == 0) {
            out.st = e.st;
            out.wb = e.wb;
            out.bd = e.bd;
            out.bl = e.bl;
            out.dw = e.dw;
            out.db = e.db;
            return true;
        }
        int wb = e.wb;
        int bd = e.bd;
        int bl = e.bl;
        int dw = e.dw;
        int db = e.db;

        if (piece_idx <= 4) {
            wb = wb_add_side_[wb][0];
            if (wb < 0) return false;
            if (piece_idx == 4) {
                if (dark) {
                    bd = bish_add_side_[bd][0];
                    if (bd < 0) return false;
                } else {
                    bl = bish_add_side_[bl][0];
                    if (bl < 0) return false;
                }
            } else {
                dw = def_add_kind_[dw][piece_idx - 1];
            }
        } else {
            wb = wb_add_side_[wb][1];
            if (wb < 0) return false;
            if (piece_idx == 8) {
                if (dark) {
                    bd = bish_add_side_[bd][1];
                    if (bd < 0) return false;
                } else {
                    bl = bish_add_side_[bl][1];
                    if (bl < 0) return false;
                }
            } else {
                db = def_add_kind_[db][piece_idx - 5];
            }
        }
        out.wb = static_cast<uint16_t>(wb);
        out.bd = static_cast<uint8_t>(bd);
        out.bl = static_cast<uint8_t>(bl);
        out.dw = static_cast<uint8_t>(dw);
        out.db = static_cast<uint8_t>(db);
        out.st = encode_state(wb, bd, bl, dw, db);
        return true;
    }

    struct TempoEntry {
        StateEntry base;
        uint32_t had;
    };

    StateVec run_tempo_pairs(const StateVec& start,
                             const std::vector<TempoPairSpec>& pairs) const {
        std::vector<TempoEntry> cur;
        cur.reserve(start.size());
        for (const auto& e : start) {
            cur.push_back(TempoEntry{e, 0u});
        }

        std::vector<TempoEntry> nxt;
        for (const auto& tp : pairs) {
            if (tp.mask_u == 0 || tp.mask_v == 0) return {};
            int opts_u[9], opts_v[9];
            int nu = list_pieces(tp.mask_u, opts_u);
            int nv = list_pieces(tp.mask_v, opts_v);

            struct PairOpt {
                int pu, pv;
                uint32_t is_tempo;
            };
            std::vector<PairOpt> popts;
            for (int i = 0; i < nu; ++i) {
                bool u_ok = (tp.tempo_piece_mask & PIECE_BITS[opts_u[i]]) != 0;
                for (int j = 0; j < nv; ++j) {
                    bool ok = u_ok && (opts_v[j] == 0);
                    popts.push_back(PairOpt{opts_u[i], opts_v[j], ok ? 1u : 0u});
                }
            }

            ++tstamp_gen_;
            nxt.clear();
            for (const auto& te : cur) {
                for (const auto& po : popts) {
                    StateEntry s1, s2;
                    if (!step_entry(te.base, po.pu, tp.dark_u, s1)) continue;
                    if (!step_entry(s1, po.pv, tp.dark_v, s2)) continue;
                    uint32_t nhad = te.had | po.is_tempo;
                    uint32_t ntst = (s2.st << 1) | nhad;
                    if (tstamp_[ntst] != tstamp_gen_) {
                        tstamp_[ntst] = tstamp_gen_;
                        tpos_[ntst] = static_cast<uint32_t>(nxt.size());
                        s2.ways = te.base.ways;
                        nxt.push_back(TempoEntry{s2, nhad});
                    } else {
                        nxt[tpos_[ntst]].base.ways += te.base.ways;
                    }
                }
            }
            cur.swap(nxt);
            if (cur.empty()) return {};
        }

        StateVec out;
        for (auto& te : cur) {
            if (te.had != 0) {
                out.push_back(std::move(te.base));
            }
        }
        return out;
    }

    void init_ways_qrn() {
        ways_qrn_.assign(max_side_ + 1, std::vector<UInt256>(n_def_, UInt256(0)));
        for (int cnt = 0; cnt <= max_side_; ++cnt) {
            for (int q = 0; q <= p_.min_q; ++q) {
                for (int r = 0; r <= p_.min_r; ++r) {
                    for (int n = 0; n <= p_.min_n; ++n) {
                        int id = encode_def(q, r, n);
                        UInt256 sum(0);
                        for (int dq = 0; dq <= cnt; ++dq) {
                            if (q + dq < p_.min_q) continue;
                            for (int dr = 0; dq + dr <= cnt; ++dr) {
                                if (r + dr < p_.min_r) continue;
                                int dn = cnt - dq - dr;
                                if (n + dn < p_.min_n) continue;
                                sum += C_[cnt][dq] * C_[cnt - dq][dr];
                            }
                        }
                        ways_qrn_[cnt][id] = sum;
                    }
                }
            }
        }
    }

    UInt256 geom_one_window(int bd, int bl, int oth) const {
        const int D1 = p_.w1_dark;
        const int L1 = p_.w1_light;
        const int D_rest = p_.w2_dark + p_.r_dark;
        const int L_rest = p_.w2_light + p_.r_light;
        if (bd > D1 + D_rest || bl > L1 + L_rest) return UInt256(0);
        if (bd + bl + oth > D1 + L1 + D_rest + L_rest) return UInt256(0);

        UInt256 total(0);
        int max_bd1 = std::min({bd, D1, p_.win_max_bish});
        int max_bl1 = std::min({bl, L1, p_.win_max_bish});
        for (int bd1 = std::max(0, bd - D_rest); bd1 <= max_bd1; ++bd1) {
            UInt256 w_bd = C_[D1][bd1] * C_[D_rest][bd - bd1];
            for (int bl1 = std::max(0, bl - L_rest); bl1 <= max_bl1; ++bl1) {
                if (bd1 + bl1 > p_.win_max_men) continue;
                UInt256 w_b = w_bd * C_[L1][bl1] * C_[L_rest][bl - bl1];
                int rem1 = (D1 + L1) - bd1 - bl1;
                int rem_rest = (D_rest + L_rest) - (bd - bd1) - (bl - bl1);
                int max_o1 = std::min({oth, rem1, p_.win_max_men - bd1 - bl1});
                int min_o1 = std::max(0, oth - rem_rest);
                UInt256 w_o(0);
                for (int o1 = min_o1; o1 <= max_o1; ++o1) {
                    w_o += C_[rem1][o1] * C_[rem_rest][oth - o1];
                }
                total += w_b * w_o;
            }
        }
        return total;
    }

    // For two-window V0: W1 sparse OR W2 sparse = |W1 sparse| + |W2 sparse| - |W1 & W2 sparse|.
    UInt256 geom_two_windows(int bd, int bl, int oth) const {
        // Compute |W1 sparse| and |W2 sparse| separately (allows W1 and W2 sizes to differ in mini tests).
        auto single = [&](int Da, int La, int Db, int Lb) -> UInt256 {
            if (bd > Da + Db || bl > La + Lb) return UInt256(0);
            if (bd + bl + oth > Da + La + Db + Lb) return UInt256(0);
            UInt256 tot(0);
            int mbd1 = std::min({bd, Da, p_.win_max_bish});
            int mbl1 = std::min({bl, La, p_.win_max_bish});
            for (int bd1 = std::max(0, bd - Db); bd1 <= mbd1; ++bd1) {
                UInt256 w_bd = C_[Da][bd1] * C_[Db][bd - bd1];
                for (int bl1 = std::max(0, bl - Lb); bl1 <= mbl1; ++bl1) {
                    if (bd1 + bl1 > p_.win_max_men) continue;
                    UInt256 w_b = w_bd * C_[La][bl1] * C_[Lb][bl - bl1];
                    int rem1 = (Da + La) - bd1 - bl1;
                    int rem_rest = (Db + Lb) - (bd - bd1) - (bl - bl1);
                    int max_o1 = std::min({oth, rem1, p_.win_max_men - bd1 - bl1});
                    int min_o1 = std::max(0, oth - rem_rest);
                    UInt256 w_o(0);
                    for (int o1 = min_o1; o1 <= max_o1; ++o1) {
                        w_o += C_[rem1][o1] * C_[rem_rest][oth - o1];
                    }
                    tot += w_b * w_o;
                }
            }
            return tot;
        };

        UInt256 w1 = single(p_.w1_dark, p_.w1_light, p_.w2_dark + p_.r_dark, p_.w2_light + p_.r_light);
        UInt256 w2 = single(p_.w2_dark, p_.w2_light, p_.w1_dark + p_.r_dark, p_.w1_light + p_.r_light);

        // Both W1 and W2 sparse simultaneously:
        const int D1 = p_.w1_dark, L1 = p_.w1_light;
        const int D2 = p_.w2_dark, L2 = p_.w2_light;
        const int DR = p_.r_dark, LR = p_.r_light;
        UInt256 both(0);
        if (bd <= D1 + D2 + DR && bl <= L1 + L2 + LR && bd + bl + oth <= D1 + L1 + D2 + L2 + DR + LR) {
            int mbd1 = std::min({bd, D1, p_.win_max_bish});
            for (int bd1 = 0; bd1 <= mbd1; ++bd1) {
                int mbd2 = std::min({bd - bd1, D2, p_.win_max_bish});
                for (int bd2 = std::max(0, bd - bd1 - DR); bd2 <= mbd2; ++bd2) {
                    int bdr = bd - bd1 - bd2;
                    UInt256 c_bd = C_[D1][bd1] * C_[D2][bd2] * C_[DR][bdr];
                    int mbl1 = std::min({bl, L1, p_.win_max_bish});
                    for (int bl1 = 0; bl1 <= mbl1; ++bl1) {
                        if (bd1 + bl1 > p_.win_max_men) continue;
                        int mbl2 = std::min({bl - bl1, L2, p_.win_max_bish});
                        for (int bl2 = std::max(0, bl - bl1 - LR); bl2 <= mbl2; ++bl2) {
                            if (bd2 + bl2 > p_.win_max_men) continue;
                            int blr = bl - bl1 - bl2;
                            UInt256 c_b = c_bd * C_[L1][bl1] * C_[L2][bl2] * C_[LR][blr];
                            int rem1 = (D1 + L1) - bd1 - bl1;
                            int rem2 = (D2 + L2) - bd2 - bl2;
                            int remr = (DR + LR) - bdr - blr;
                            int mo1 = std::min({oth, rem1, p_.win_max_men - bd1 - bl1});
                            UInt256 c_o(0);
                            for (int o1 = 0; o1 <= mo1; ++o1) {
                                int mo2 = std::min({oth - o1, rem2, p_.win_max_men - bd2 - bl2});
                                int min_o2 = std::max(0, oth - o1 - remr);
                                for (int o2 = min_o2; o2 <= mo2; ++o2) {
                                    int orr = oth - o1 - o2;
                                    c_o += C_[rem1][o1] * C_[rem2][o2] * C_[remr][orr];
                                }
                            }
                            both += c_b * c_o;
                        }
                    }
                }
            }
        }
        return (w1 + w2) - both;
    }

    void build_free_table() {
        const int max_b = p_.max_b_col;
        const int max_tot = p_.tot_nonking;
        std::vector<UInt256> geom((max_b + 1) * (max_b + 1) * (max_tot + 1), UInt256(0));
        auto g_at = [&](int bd, int bl, int oth) -> UInt256& {
            return geom[(bd * (max_b + 1) + bl) * (max_tot + 1) + oth];
        };
        for (int bd = 0; bd <= max_b; ++bd) {
            for (int bl = 0; bl <= max_b; ++bl) {
                for (int oth = 0; bd + bl + oth <= max_tot; ++oth) {
                    g_at(bd, bl, oth) = p_.two_windows ? geom_two_windows(bd, bl, oth)
                                                       : geom_one_window(bd, bl, oth);
                }
            }
        }

        free_table_.assign(total_states_, UInt256(0));
        const uint32_t n_prefixes = static_cast<uint32_t>(n_wb_) * n_bish_ * n_bish_;
        const int S_side = max_side_ + 1;
        std::vector<UInt256> pair_weight(S_side * S_side);

        for (uint32_t pref = 0; pref < n_prefixes; ++pref) {
            int wb_id, bd_id, bl_id;
            decode_prefix(pref, wb_id, bd_id, bl_id);
            auto [w0, b0] = idx_to_wb_[wb_id];
            auto [wbd0, bbd0] = idx_to_bish_[bd_id];
            auto [wbl0, bbl0] = idx_to_bish_[bl_id];

            // Accumulate geometric + bishop-choice weights into (dwo, dbo) pairs!
            std::fill(pair_weight.begin(), pair_weight.end(), UInt256(0));
            bool any = false;

            for (int w_tot = std::max(p_.min_w, w0); w_tot <= p_.max_w; ++w_tot) {
                int b_tot = p_.tot_nonking - w_tot;
                if (b_tot < p_.min_w || b_tot > p_.max_w || b_tot < b0) continue;
                int dw = w_tot - w0;
                int db = b_tot - b0;

                int min_dwbd = std::max(0, p_.min_b_col - wbd0);
                int max_dwbd = std::min(dw, p_.max_b_col - wbd0 - bbd0);
                int min_dbbd = std::max(0, p_.min_b_col - bbd0);

                int min_dwbl = std::max(0, p_.min_b_col - wbl0);
                int max_dwbl = std::min(dw, p_.max_b_col - wbl0 - bbl0);
                int min_dbbl = std::max(0, p_.min_b_col - bbl0);

                for (int dwbd = min_dwbd; dwbd <= max_dwbd; ++dwbd) {
                    int max_dbbd = std::min(db, p_.max_b_col - wbd0 - bbd0 - dwbd);
                    for (int dbbd = min_dbbd; dbbd <= max_dbbd; ++dbbd) {
                        int bd = dwbd + dbbd;
                        UInt256 c_bd = C_[bd][dwbd];
                        for (int dwbl = min_dwbl; dwbl <= std::min(max_dwbl, dw - dwbd); ++dwbl) {
                            int dwo = dw - dwbd - dwbl;
                            int max_dbbl = std::min(db - dbbd, p_.max_b_col - wbl0 - bbl0 - dwbl);
                            for (int dbbl = min_dbbl; dbbl <= max_dbbl; ++dbbl) {
                                int dbo = db - dbbd - dbbl;
                                int bl = dwbl + dbbl;
                                int oth = dwo + dbo;
                                const UInt256& gw = g_at(bd, bl, oth);
                                if (gw.is_zero()) continue;
                                UInt256 term = gw * c_bd * C_[bl][dwbl] * C_[oth][dwo];
                                pair_weight[dwo * S_side + dbo] += term;
                                any = true;
                            }
                        }
                    }
                }
            }

            if (!any) continue;

            // Two-step matrix product: Out[defW][defB] = sum_{dwo, dbo} WaysQRN[dwo][defW] * PW[dwo][dbo] * WaysQRN[dbo][defB]
            std::vector<UInt256> mid(S_side * n_def_, UInt256(0));
            for (int dwo = 0; dwo <= max_side_; ++dwo) {
                for (int dbo = 0; dbo <= max_side_; ++dbo) {
                    const UInt256& pw = pair_weight[dwo * S_side + dbo];
                    if (pw.is_zero()) continue;
                    for (int db_id = 0; db_id < n_def_; ++db_id) {
                        const UInt256& wb_ways = ways_qrn_[dbo][db_id];
                        if (!wb_ways.is_zero()) {
                            mid[dwo * n_def_ + db_id] += pw * wb_ways;
                        }
                    }
                }
            }

            uint32_t base_idx = pref * static_cast<uint32_t>(n_def_ * n_def_);
            for (int dwo = 0; dwo <= max_side_; ++dwo) {
                for (int dw_id = 0; dw_id < n_def_; ++dw_id) {
                    const UInt256& ww_ways = ways_qrn_[dwo][dw_id];
                    if (ww_ways.is_zero()) continue;
                    uint32_t row = base_idx + static_cast<uint32_t>(dw_id * n_def_);
                    for (int db_id = 0; db_id < n_def_; ++db_id) {
                        const UInt256& mval = mid[dwo * n_def_ + db_id];
                        if (!mval.is_zero()) {
                            free_table_[row + db_id] += ww_ways * mval;
                        }
                    }
                }
            }
        }
    }
};

// Fixed 32 special squares on the real 64-square board (all squares in files a..e
// except a1, a8 and R0 = {d1, d2, d3, e1, e2, e4}).
struct BoardPartition {
    std::vector<int> tw_u, tw_v;
    std::vector<uint16_t> tw_piece;
    std::vector<int> tb_u, tb_v;
    std::vector<uint16_t> tb_piece;
    std::vector<int> other_spec;
    std::vector<int> free_sqs;  // 12 in W1 (f1-h4), 12 in W2 (f5-h8), 6 in R0
};

BoardPartition make_board_partition() {
    BoardPartition bp;
    bp.tw_u = {sq("b1"), sq("a2"), sq("b2")};
    bp.tw_v = {sq("c1"), sq("a3"), sq("c3")};
    bp.tw_piece = {mask_of("QR"), mask_of("QR"), mask_of("QB")};

    bp.tb_u = {sq("b8"), sq("a7"), sq("b7")};
    bp.tb_v = {sq("c8"), sq("a6"), sq("c6")};
    bp.tb_piece = {mask_of("qr"), mask_of("qr"), mask_of("qb")};

    std::array<bool, 64> used{};
    used[sq("a1")] = true;
    used[sq("a8")] = true;
    for (int s : bp.tw_u) used[s] = true;
    for (int s : bp.tw_v) used[s] = true;
    for (int s : bp.tb_u) used[s] = true;
    for (int s : bp.tb_v) used[s] = true;

    const std::vector<int> r0 = {sq("d1"), sq("d2"), sq("d3"), sq("e1"), sq("e2"), sq("e4")};
    std::array<bool, 64> is_free{};
    for (int s : r0) is_free[s] = true;
    for (int f = 5; f < 8; ++f) {
        for (int r = 0; r < 8; ++r) {
            is_free[8 * r + f] = true;
        }
    }

    for (int s = 0; s < 64; ++s) {
        if (!used[s] && is_free[s]) {
            bp.free_sqs.push_back(s);
        }
    }

    // Order the 20 remaining special squares in files a..e so local rays stay contiguous.
    const std::vector<std::string> ordered_other = {
        "c5", "c4", "c2", "a4", "d5", "d7", "e7", "e8", "e6", "b5",
        "b4", "b3", "d4", "e3", "d6", "e5", "b6", "a5", "c7", "d8"
    };
    for (const auto& name : ordered_other) {
        int s = sq(name);
        assert(!used[s] && !is_free[s]);
        used[s] = true;
        bp.other_spec.push_back(s);
    }
    for (int s = 0; s < 64; ++s) {
        assert(used[s] || is_free[s]);
    }
    assert(bp.other_spec.size() == 20);
    assert(bp.free_sqs.size() == 30);
    return bp;
}

std::array<uint16_t, 64> v0_base_mask() {
    std::array<uint16_t, 64> m;
    m.fill(MASK_ALL);
    m[sq("a1")] = BIT_WK;
    m[sq("a8")] = BIT_BK;
    m[sq("b1")] = mask_of("NBRQnb");
    m[sq("a2")] = mask_of("NBRQnb");
    m[sq("b2")] = mask_of("NBRQnr");
    m[sq("b8")] = mask_of("nbrqBN");
    m[sq("a7")] = mask_of("nbrqBN");
    m[sq("b7")] = mask_of("nbrqRN");
    m[sq("b3")] = mask_no("n");
    m[sq("c2")] = mask_no("n");
    m[sq("b6")] = mask_no("N");
    m[sq("c7")] = mask_no("N");
    return m;
}

UInt256 count_board_box(const ExactCounter& counter,
                        const BoardPartition& bp,
                        const std::array<uint16_t, 64>& raw_box) {
    auto v0m = v0_base_mask();
    std::array<uint16_t, 64> m{};
    for (int s = 0; s < 64; ++s) {
        m[s] = static_cast<uint16_t>(raw_box[s] & v0m[s]);
        if (m[s] == 0) return UInt256(0);
    }
    if (m[sq("a1")] != BIT_WK || m[sq("a8")] != BIT_BK) return UInt256(0);
    for (int s : bp.free_sqs) {
        if (m[s] != MASK_ALL) {
            throw std::runtime_error("Box constrains a square in W1/W2/R0");
        }
    }

    std::vector<ExactCounter::TempoPairSpec> tw(3), tb(3);
    for (int i = 0; i < 3; ++i) {
        tw[i] = {m[bp.tw_u[i]], is_dark_sq(bp.tw_u[i]), bp.tw_piece[i],
                 m[bp.tw_v[i]], is_dark_sq(bp.tw_v[i])};
        tb[i] = {m[bp.tb_u[i]], is_dark_sq(bp.tb_u[i]), bp.tb_piece[i],
                 m[bp.tb_v[i]], is_dark_sq(bp.tb_v[i])};
    }
    std::vector<ExactCounter::SqSpec> other;
    other.reserve(bp.other_spec.size());
    for (int s : bp.other_spec) {
        other.push_back({m[s], is_dark_sq(s)});
    }
    return counter.count_special(tw, tb, std::move(other));
}

ModelParams chess_params(bool two_windows, int r_dark = 2, int r_light = 4) {
    ModelParams p{};
    p.min_w = 11;
    p.max_w = 15;
    p.tot_nonking = 26;
    p.min_q = 1;
    p.min_r = 2;
    p.min_n = 2;
    p.min_b_col = 1;
    p.max_b_col = 4;
    p.w1_dark = 6;
    p.w1_light = 6;
    p.w2_dark = 6;
    p.w2_light = 6;
    p.r_dark = r_dark;
    p.r_light = r_light;
    p.win_max_men = 5;
    p.win_max_bish = 3;
    p.two_windows = two_windows;
    return p;
}

struct PreparedBox {
    bool valid{false};
    int r_dark{0};
    int r_light{0};
    std::vector<ExactCounter::TempoPairSpec> tw;
    std::vector<ExactCounter::TempoPairSpec> tb;
    std::vector<ExactCounter::SqSpec> other;
};

// Move every unconstrained (MASK_ALL) square outside {a1, a8} U T_W U T_B U W1 U W2
// into (r_dark, r_light) so the box DP only branches on constrained squares.
PreparedBox prepare_box_dynamic(const BoardPartition& bp,
                                const std::array<uint16_t, 64>& raw_box) {
    PreparedBox pb;
    auto v0m = v0_base_mask();
    std::array<uint16_t, 64> m{};
    for (int s = 0; s < 64; ++s) {
        m[s] = static_cast<uint16_t>(raw_box[s] & v0m[s]);
        if (m[s] == 0) return pb;
    }
    if (m[sq("a1")] != BIT_WK || m[sq("a8")] != BIT_BK) return pb;

    // Verify W1 (f1-h4) and W2 (f5-h8) are completely unconstrained.
    for (int f = 5; f < 8; ++f) {
        for (int r = 0; r < 8; ++r) {
            if (m[8 * r + f] != MASK_ALL) {
                throw std::runtime_error("Box constrains a square in W1 or W2");
            }
        }
    }

    pb.tw.resize(3);
    pb.tb.resize(3);
    for (int i = 0; i < 3; ++i) {
        pb.tw[i] = {m[bp.tw_u[i]], is_dark_sq(bp.tw_u[i]), bp.tw_piece[i],
                    m[bp.tw_v[i]], is_dark_sq(bp.tw_v[i])};
        pb.tb[i] = {m[bp.tb_u[i]], is_dark_sq(bp.tb_u[i]), bp.tb_piece[i],
                    m[bp.tb_v[i]], is_dark_sq(bp.tb_v[i])};
    }

    std::array<bool, 64> in_tempo_or_king{};
    in_tempo_or_king[sq("a1")] = true;
    in_tempo_or_king[sq("a8")] = true;
    for (int s : bp.tw_u) in_tempo_or_king[s] = true;
    for (int s : bp.tw_v) in_tempo_or_king[s] = true;
    for (int s : bp.tb_u) in_tempo_or_king[s] = true;
    for (int s : bp.tb_v) in_tempo_or_king[s] = true;

    for (int f = 0; f < 5; ++f) {
        for (int r = 0; r < 8; ++r) {
            int s = 8 * r + f;
            if (in_tempo_or_king[s]) continue;
            if (m[s] == MASK_ALL) {
                if (is_dark_sq(s)) ++pb.r_dark;
                else ++pb.r_light;
            } else {
                pb.other.push_back({m[s], is_dark_sq(s)});
            }
        }
    }
    pb.valid = true;
    return pb;
}

UInt256 count_single_dynamic(bool two_windows,
                             const BoardPartition& bp,
                             const std::array<uint16_t, 64>& raw_box) {
    PreparedBox pb = prepare_box_dynamic(bp, raw_box);
    if (!pb.valid) return UInt256(0);
    ExactCounter counter(chess_params(two_windows, pb.r_dark, pb.r_light));
    return counter.count_special(pb.tw, pb.tb, std::move(pb.other));
}

// Sum count_board_box(counter, bp, bx) over a list of disjoint boxes by merging
// shared prefixes and shared suffixes into a canonical 22-level minimized DAG.
UInt256 count_boxes_dag(const ExactCounter& counter,
                        const BoardPartition& bp,
                        const std::vector<std::array<uint16_t, 64>>& raw_boxes) {
    using EdgeLabel = std::array<uint16_t, 6>;
    constexpr int LEVELS = 22;  // 0: TW, 1: TB, 2..21: bp.other_spec[0..19]

    std::vector<std::map<EdgeLabel, int>> trie_ch(1);
    std::vector<uint64_t> trie_mult(1, 0);
    const auto v0m = v0_base_mask();
    bool any_valid = false;

    for (const auto& raw : raw_boxes) {
        std::array<uint16_t, 64> m{};
        bool ok = true;
        for (int s = 0; s < 64; ++s) {
            m[s] = static_cast<uint16_t>(raw[s] & v0m[s]);
            if (m[s] == 0) {
                ok = false;
                break;
            }
        }
        if (!ok || m[sq("a1")] != BIT_WK || m[sq("a8")] != BIT_BK) continue;
        for (int s : bp.free_sqs) {
            if (m[s] != MASK_ALL) {
                throw std::runtime_error("Box constrains a square in W1/W2/R0");
            }
        }

        std::array<EdgeLabel, LEVELS> seq{};
        seq[0] = {m[bp.tw_u[0]], m[bp.tw_v[0]],
                  m[bp.tw_u[1]], m[bp.tw_v[1]],
                  m[bp.tw_u[2]], m[bp.tw_v[2]]};
        seq[1] = {m[bp.tb_u[0]], m[bp.tb_v[0]],
                  m[bp.tb_u[1]], m[bp.tb_v[1]],
                  m[bp.tb_u[2]], m[bp.tb_v[2]]};
        for (int k = 0; k < 20; ++k) {
            seq[2 + k] = {m[bp.other_spec[k]], 0, 0, 0, 0, 0};
        }

        int u = 0;
        for (int lvl = 0; lvl < LEVELS; ++lvl) {
            auto it = trie_ch[u].find(seq[lvl]);
            if (it == trie_ch[u].end()) {
                int nxt = static_cast<int>(trie_ch.size());
                trie_ch[u].emplace(seq[lvl], nxt);
                trie_ch.emplace_back();
                trie_mult.push_back(0);
                u = nxt;
            } else {
                u = it->second;
            }
        }
        ++trie_mult[u];
        any_valid = true;
    }

    if (!any_valid) return UInt256(0);

    struct DagNode {
        std::vector<std::pair<EdgeLabel, int>> edges;  // child local index in level + 1
        uint64_t leaf_mult{0};
    };

    struct CanonKey {
        int lvl;
        std::vector<std::pair<EdgeLabel, int>> edges;
        uint64_t leaf_mult;
        bool operator<(const CanonKey& o) const {
            if (lvl != o.lvl) return lvl < o.lvl;
            if (leaf_mult != o.leaf_mult) return leaf_mult < o.leaf_mult;
            return edges < o.edges;
        }
    };

    std::array<std::vector<DagNode>, LEVELS + 1> dag_levels;
    std::map<CanonKey, int> memo;

    auto canon = [&](auto& self, int u, int lvl) -> int {
        CanonKey key;
        key.lvl = lvl;
        if (lvl == LEVELS) {
            key.leaf_mult = trie_mult[u];
        } else {
            key.edges.reserve(trie_ch[u].size());
            for (const auto& [lbl, v] : trie_ch[u]) {
                int cv = self(self, v, lvl + 1);
                key.edges.emplace_back(lbl, cv);
            }
        }
        auto it = memo.find(key);
        if (it != memo.end()) return it->second;
        int local_id = static_cast<int>(dag_levels[lvl].size());
        dag_levels[lvl].push_back(DagNode{key.edges, key.leaf_mult});
        memo.emplace(std::move(key), local_id);
        return local_id;
    };

    int root_local = canon(canon, 0, 0);
    assert(root_local == 0 && dag_levels[0].size() == 1);

    std::vector<ExactCounter::StateVec> cur_vecs(1);
    cur_vecs[0] = counter.initial_vec();

    for (int lvl = 0; lvl < LEVELS; ++lvl) {
        std::vector<ExactCounter::StateVec> nxt_vecs(dag_levels[lvl + 1].size());
        for (size_t uid = 0; uid < dag_levels[lvl].size(); ++uid) {
            if (cur_vecs[uid].empty()) continue;
            for (const auto& [lbl, cid] : dag_levels[lvl][uid].edges) {
                ExactCounter::StateVec stepped;
                if (lvl == 0) {
                    std::vector<ExactCounter::TempoPairSpec> tw(3);
                    for (int i = 0; i < 3; ++i) {
                        tw[i] = {lbl[2 * i], is_dark_sq(bp.tw_u[i]), bp.tw_piece[i],
                                 lbl[2 * i + 1], is_dark_sq(bp.tw_v[i])};
                    }
                    stepped = counter.step_tempo_vec(cur_vecs[uid], tw);
                } else if (lvl == 1) {
                    std::vector<ExactCounter::TempoPairSpec> tb(3);
                    for (int i = 0; i < 3; ++i) {
                        tb[i] = {lbl[2 * i], is_dark_sq(bp.tb_u[i]), bp.tb_piece[i],
                                 lbl[2 * i + 1], is_dark_sq(bp.tb_v[i])};
                    }
                    stepped = counter.step_tempo_vec(cur_vecs[uid], tb);
                } else {
                    int s = bp.other_spec[lvl - 2];
                    stepped = counter.step_sq_vec(cur_vecs[uid], {lbl[0], is_dark_sq(s)});
                }
                counter.merge_into(nxt_vecs[cid], stepped);
            }
            ExactCounter::StateVec().swap(cur_vecs[uid]);
        }
        cur_vecs.swap(nxt_vecs);
    }

    UInt256 total(0);
    for (size_t uid = 0; uid < dag_levels[LEVELS].size(); ++uid) {
        if (cur_vecs[uid].empty()) continue;
        total += UInt256(dag_levels[LEVELS][uid].leaf_mult) * counter.dot_free(cur_vecs[uid]);
    }
    return total;
}

void run_self_test() {
    // 1. UInt256 arithmetic check across 128-bit and 192-bit boundaries.
    {
        UInt256 a = UInt256::from_dec("1533754377168372960248069446605339072");
        assert(a.to_string() == "1533754377168372960248069446605339072");
        UInt256 b = UInt256::from_dec("1692096019191359544948018317024");
        UInt256 prod = a * b;
        assert(prod.to_string() ==
               "2595259676023926918419974667302782268513808051099171744970309961728");
        assert((prod + b) - b == prod);
        bool caught = false;
        try {
            UInt256 big = UInt256::from_dec("989628016790905109130406427680813272172134616");
            (void)(a * big);
        } catch (const std::overflow_error&) {
            caught = true;
        }
        assert(caught);
    }

    // 2. Exhaustive brute-force test on a miniature 10-square board.
    {
        ModelParams mp{};
        mp.min_w = 3;
        mp.max_w = 4;
        mp.tot_nonking = 7;
        mp.min_q = 1;
        mp.min_r = 0;
        mp.min_n = 0;
        mp.min_b_col = 1;
        mp.max_b_col = 3;
        mp.w1_dark = 1;
        mp.w1_light = 1;
        mp.w2_dark = 1;
        mp.w2_light = 1;
        mp.r_dark = 1;
        mp.r_light = 0;
        mp.win_max_men = 1;
        mp.win_max_bish = 1;

        uint16_t m0 = mask_of("QRBNb");
        uint16_t m1 = mask_of(".Qrnb");
        uint16_t m2 = mask_of("qrbnN");
        uint16_t m3 = mask_of(".QRqn");
        uint16_t m4 = mask_no("Q");

        const uint16_t masks[10] = {m0, m1, m2, m3, m4, MASK_ALL, MASK_ALL, MASK_ALL, MASK_ALL, MASK_ALL};
        const bool darks[10] = {true, false, false, true, false, true, false, true, false, true};
        const uint16_t pbits[9] = {BIT_EMPTY, BIT_WQ, BIT_WR, BIT_WN, BIT_WB, BIT_BQ, BIT_BR, BIT_BN, BIT_BB};

        uint64_t bf_one = 0, bf_two = 0;
        int board[10]{};
        auto dfs = [&](auto& self, int idx) -> void {
            if (idx == 10) {
                bool wt = ((board[0] == 1 || board[0] == 2) && board[1] == 0);
                bool bt = ((board[2] == 5 || board[2] == 8) && board[3] == 0);
                if (!wt || !bt) return;
                int w = 0, b = 0, wq = 0, wr = 0, wn = 0, wbd = 0, wbl = 0;
                int bq = 0, br = 0, bn = 0, bbd = 0, bbl = 0;
                for (int i = 0; i < 10; ++i) {
                    int p = board[i];
                    if (p == 0) continue;
                    if (p <= 4) {
                        ++w;
                        if (p == 1) ++wq;
                        else if (p == 2) ++wr;
                        else if (p == 3) ++wn;
                        else if (darks[i]) ++wbd;
                        else ++wbl;
                    } else {
                        ++b;
                        if (p == 5) ++bq;
                        else if (p == 6) ++br;
                        else if (p == 7) ++bn;
                        else if (darks[i]) ++bbd;
                        else ++bbl;
                    }
                }
                if (w + b != mp.tot_nonking) return;
                if (w < mp.min_w || w > mp.max_w) return;
                if (b < mp.min_w || b > mp.max_w) return;
                if (wq < mp.min_q || wr < mp.min_r || wn < mp.min_n) return;
                if (bq < mp.min_q || br < mp.min_r || bn < mp.min_n) return;
                if (wbd < mp.min_b_col || bbd < mp.min_b_col || wbd + bbd > mp.max_b_col) return;
                if (wbl < mp.min_b_col || bbl < mp.min_b_col || wbl + bbl > mp.max_b_col) return;

                int m_w1 = (board[5] != 0) + (board[6] != 0);
                int bd_w1 = (board[5] == 4 || board[5] == 8);
                int bl_w1 = (board[6] == 4 || board[6] == 8);
                bool ok1 = (m_w1 <= mp.win_max_men && bd_w1 <= mp.win_max_bish && bl_w1 <= mp.win_max_bish);

                int m_w2 = (board[7] != 0) + (board[8] != 0);
                int bd_w2 = (board[7] == 4 || board[7] == 8);
                int bl_w2 = (board[8] == 4 || board[8] == 8);
                bool ok2 = (m_w2 <= mp.win_max_men && bd_w2 <= mp.win_max_bish && bl_w2 <= mp.win_max_bish);

                if (ok1) ++bf_one;
                if (ok1 || ok2) ++bf_two;
                return;
            }
            for (int p = 0; p < 9; ++p) {
                if (masks[idx] & pbits[p]) {
                    board[idx] = p;
                    self(self, idx + 1);
                }
            }
        };
        dfs(dfs, 0);
        assert(bf_one > 0 && bf_two > bf_one);

        mp.two_windows = false;
        ExactCounter c1(mp);
        UInt256 dp_one = c1.count_special(
            {{m0, true, mask_of("QR"), m1, false}},
            {{m2, false, mask_of("qb"), m3, true}},
            {{m4, false}});

        mp.two_windows = true;
        ExactCounter c2(mp);
        UInt256 dp_two = c2.count_special(
            {{m0, true, mask_of("QR"), m1, false}},
            {{m2, false, mask_of("qb"), m3, true}},
            {{m4, false}});

        if (dp_one != UInt256(bf_one) || dp_two != UInt256(bf_two)) {
            throw std::runtime_error("Brute-force miniature mismatch");
        }
        std::cerr << "[self-test] Miniature brute-force passed: 1-win=" << bf_one
                  << ", 2-win=" << bf_two << "\n";
    }

    // 3. Verify 928 boxes and pairwise disjointness.
    auto boxes = generate_boxes();
    if (boxes.size() != 928) {
        throw std::runtime_error("Expected 928 boxes, got " + std::to_string(boxes.size()));
    }
    for (size_t i = 0; i < boxes.size(); ++i) {
        for (size_t j = i + 1; j < boxes.size(); ++j) {
            bool overlap = true;
            for (int s = 0; s < 64; ++s) {
                if ((boxes[i].m[s] & boxes[j].m[s]) == 0) {
                    overlap = false;
                    break;
                }
            }
            if (overlap) {
                throw std::runtime_error("Boxes overlap at indices " + std::to_string(i) + ", " + std::to_string(j));
            }
        }
    }
    std::cerr << "[self-test] 928 boxes generated, 0 pairwise overlaps.\n";

    // 4. Verify exact |V0| = 1533754377168372960248069446605339072 (both sides to move).
    BoardPartition bp = make_board_partition();
    UInt256 v0_one_side = count_single_dynamic(true, bp, v0_base_mask());
    UInt256 v0_both_sides = v0_one_side * UInt256(2);
    const std::string expected_v0 = "1533754377168372960248069446605339072";
    if (v0_both_sides.to_string() != expected_v0) {
        throw std::runtime_error("|V0| mismatch: got " + v0_both_sides.to_string() +
                                 ", expected " + expected_v0);
    }
    std::cerr << "[self-test] Exact |V0| verified: " << v0_both_sides.to_string() << "\n";

    // 5. Verify minimized-DAG evaluation matches independent per-box DP on an 8-box sample,
    // and fixed 20-square DP matches dynamic free-square folding.
    ExactCounter fixed_one(chess_params(false));
    if (count_board_box(fixed_one, bp, boxes[0].m) != count_single_dynamic(false, bp, boxes[0].m)) {
        throw std::runtime_error("Fixed 20-square vs dynamic mismatch on box 0");
    }
    std::vector<std::array<uint16_t, 64>> sample;
    UInt256 sum_indep(0);
    for (size_t idx : {size_t{0}, size_t{1}, size_t{57}, size_t{279},
                       size_t{280}, size_t{281}, size_t{500}, size_t{927}}) {
        sample.push_back(boxes[idx].m);
        sum_indep += count_single_dynamic(false, bp, boxes[idx].m);
    }
    UInt256 sum_dag = count_boxes_dag(fixed_one, bp, sample);
    if (sum_indep != sum_dag) {
        throw std::runtime_error("DAG vs per-box mismatch: dag=" + sum_dag.to_string() +
                                 " indep=" + sum_indep.to_string());
    }
    std::cerr << "[self-test] Minimized-DAG matches independent per-box sum on sample.\n";
}

}  // namespace

int main(int argc, char** argv) {
    bool self_test_only = false;
    bool run_test = false;
    bool two_windows = false;
    bool from_stdin = false;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--self-test-only") {
            self_test_only = true;
        } else if (arg == "--self-test") {
            run_test = true;
        } else if (arg == "--two-windows") {
            two_windows = true;
        } else if (arg == "--stdin") {
            from_stdin = true;
        } else {
            std::cerr << "Usage: " << argv[0]
                      << " [--self-test] [--self-test-only] [--two-windows] [--stdin]\n";
            return 2;
        }
    }

    if (self_test_only || run_test) {
        run_self_test();
        if (self_test_only) return 0;
    }

    std::vector<Box> boxes = from_stdin ? read_boxes_stdin() : generate_boxes();
    BoardPartition bp = make_board_partition();
    ExactCounter counter(chess_params(two_windows));

    std::vector<std::array<uint16_t, 64>> boxes_c7, boxes_b6;
    for (const auto& bx : boxes) {
        if (bx.kind == 'A') boxes_c7.push_back(bx.m);
        else if (bx.kind == 'B') boxes_b6.push_back(bx.m);
        else throw std::runtime_error("Unknown box kind");
    }

    UInt256 sum_c7 = count_boxes_dag(counter, bp, boxes_c7);
    UInt256 sum_b6 = count_boxes_dag(counter, bp, boxes_b6);
    UInt256 total_both = (sum_c7 + sum_b6) * UInt256(2);

    std::cout << "window_mode: " << (two_windows ? "f1-h4_or_f5-h8 (full V0)" : "f1-h4 (solve/REPORT.md)") << "\n";
    std::cout << "boxes_c7: " << boxes_c7.size() << "\n";
    std::cout << "boxes_b6: " << boxes_b6.size() << "\n";
    std::cout << "c7: " << sum_c7.to_string() << "\n";
    std::cout << "b6: " << sum_b6.to_string() << "\n";
    std::cout << "total_with_mirror: " << total_both.to_string() << "\n";
    return 0;
}
