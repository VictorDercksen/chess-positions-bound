import ChessBound.LowFast
import ChessBound.LowLit

/-! The waiting men, the tempo rooks and the order of the squares. -/

namespace Chess.Low

def T : Tmp := ⟨5, 13, 8, 16⟩

def K0 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 1, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 26, ⟨.white, .rook⟩⟩,
  ⟨13, 33, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 43, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 58, ⟨.black, .rook⟩⟩,
  ⟨20, 25, ⟨.black, .knight⟩⟩,
  ⟨21, 21, ⟨.black, .knight⟩⟩,
  ⟨22, 47, ⟨.black, .bishop⟩⟩,
  ⟨23, 28, ⟨.black, .bishop⟩⟩]

def K1 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 1, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 26, ⟨.white, .rook⟩⟩,
  ⟨13, 33, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 43, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 58, ⟨.black, .rook⟩⟩,
  ⟨20, 25, ⟨.black, .knight⟩⟩,
  ⟨21, 21, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 28, ⟨.black, .bishop⟩⟩]

def K2 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 1, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 26, ⟨.white, .rook⟩⟩,
  ⟨13, 33, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 43, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 58, ⟨.black, .rook⟩⟩,
  ⟨20, 25, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 28, ⟨.black, .bishop⟩⟩]

def K3 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 1, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 26, ⟨.white, .rook⟩⟩,
  ⟨13, 33, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 43, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 58, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 28, ⟨.black, .bishop⟩⟩]

def K4 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 1, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 26, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 43, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 58, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 28, ⟨.black, .bishop⟩⟩]

def K5 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 1, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 26, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 43, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 28, ⟨.black, .bishop⟩⟩]

def K6 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 1, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 26, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 43, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 60, ⟨.black, .bishop⟩⟩]

def K7 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 52, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 26, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 43, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 60, ⟨.black, .bishop⟩⟩]

def K8 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 52, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 53, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 43, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 60, ⟨.black, .bishop⟩⟩]

def K9 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 52, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 53, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 63, ⟨.white, .bishop⟩⟩,
  ⟨16, 44, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 60, ⟨.black, .bishop⟩⟩]

def K10 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 52, ⟨.white, .queen⟩⟩,
  ⟨11, 60, ⟨.white, .queen⟩⟩,
  ⟨12, 53, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 63, ⟨.white, .bishop⟩⟩,
  ⟨16, 53, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 60, ⟨.black, .bishop⟩⟩]

def K11 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 52, ⟨.white, .queen⟩⟩,
  ⟨11, 53, ⟨.white, .queen⟩⟩,
  ⟨12, 53, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 63, ⟨.white, .bishop⟩⟩,
  ⟨16, 53, ⟨.white, .bishop⟩⟩,
  ⟨17, 61, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 60, ⟨.black, .bishop⟩⟩]

def K12 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 52, ⟨.white, .queen⟩⟩,
  ⟨11, 53, ⟨.white, .queen⟩⟩,
  ⟨12, 53, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 63, ⟨.white, .bishop⟩⟩,
  ⟨16, 53, ⟨.white, .bishop⟩⟩,
  ⟨17, 55, ⟨.black, .queen⟩⟩,
  ⟨18, 63, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 60, ⟨.black, .bishop⟩⟩]

def K13 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 52, ⟨.white, .queen⟩⟩,
  ⟨11, 53, ⟨.white, .queen⟩⟩,
  ⟨12, 53, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 62, ⟨.white, .knight⟩⟩,
  ⟨15, 63, ⟨.white, .bishop⟩⟩,
  ⟨16, 53, ⟨.white, .bishop⟩⟩,
  ⟨17, 55, ⟨.black, .queen⟩⟩,
  ⟨18, 54, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 60, ⟨.black, .bishop⟩⟩]

def K14 : List Tok := [
  ⟨0, 51, ⟨.white, .pawn⟩⟩,
  ⟨1, 53, ⟨.white, .pawn⟩⟩,
  ⟨2, 45, ⟨.white, .pawn⟩⟩,
  ⟨3, 54, ⟨.white, .pawn⟩⟩,
  ⟨4, 46, ⟨.white, .pawn⟩⟩,
  ⟨5, 12, ⟨.black, .pawn⟩⟩,
  ⟨6, 10, ⟨.black, .pawn⟩⟩,
  ⟨7, 18, ⟨.black, .pawn⟩⟩,
  ⟨8, 9, ⟨.black, .pawn⟩⟩,
  ⟨9, 17, ⟨.black, .pawn⟩⟩,
  ⟨10, 52, ⟨.white, .queen⟩⟩,
  ⟨11, 53, ⟨.white, .queen⟩⟩,
  ⟨12, 53, ⟨.white, .rook⟩⟩,
  ⟨13, 19, ⟨.white, .knight⟩⟩,
  ⟨14, 54, ⟨.white, .knight⟩⟩,
  ⟨15, 63, ⟨.white, .bishop⟩⟩,
  ⟨16, 53, ⟨.white, .bishop⟩⟩,
  ⟨17, 55, ⟨.black, .queen⟩⟩,
  ⟨18, 54, ⟨.black, .queen⟩⟩,
  ⟨19, 46, ⟨.black, .rook⟩⟩,
  ⟨20, 42, ⟨.black, .knight⟩⟩,
  ⟨21, 55, ⟨.black, .knight⟩⟩,
  ⟨22, 11, ⟨.black, .bishop⟩⟩,
  ⟨23, 60, ⟨.black, .bishop⟩⟩]

def l58 : List Sq := []
def l57 : List Sq := 54 :: l58
def l56 : List Sq := 46 :: l57
def l55 : List Sq := 62 :: l56
def l54 : List Sq := 63 :: l55
def l53 : List Sq := 53 :: l54
def l52 : List Sq := 55 :: l53
def l51 : List Sq := 45 :: l52
def l50 : List Sq := 61 :: l51
def l49 : List Sq := 60 :: l50
def l48 : List Sq := 52 :: l49
def l47 : List Sq := 44 :: l48
def l46 : List Sq := 51 :: l47
def l45 : List Sq := 36 :: l46
def l44 : List Sq := 43 :: l45
def l43 : List Sq := 42 :: l44
def l42 : List Sq := 35 :: l43
def l41 : List Sq := 27 :: l42
def l40 : List Sq := 26 :: l41
def l39 : List Sq := 18 :: l40
def l38 : List Sq := 17 :: l39
def l37 : List Sq := 9 :: l38
def l36 : List Sq := 1 :: l37
def l35 : List Sq := 10 :: l36
def l34 : List Sq := 19 :: l35
def l33 : List Sq := 2 :: l34
def l32 : List Sq := 59 :: l33
def l31 : List Sq := 0 :: l32
def l30 : List Sq := 28 :: l31
def l29 : List Sq := 58 :: l30
def l28 : List Sq := 11 :: l29
def l27 : List Sq := 12 :: l28
def l26 : List Sq := 20 :: l27
def l25 : List Sq := 3 :: l26
def l24 : List Sq := 37 :: l25
def l23 : List Sq := 29 :: l24
def l22 : List Sq := 50 :: l23
def l21 : List Sq := 30 :: l22
def l20 : List Sq := 4 :: l21
def l19 : List Sq := 34 :: l20
def l18 : List Sq := 22 :: l19
def l17 : List Sq := 33 :: l18
def l16 : List Sq := 25 :: l17
def l15 : List Sq := 41 :: l16
def l14 : List Sq := 40 :: l15
def l13 : List Sq := 23 :: l14
def l12 : List Sq := 24 :: l13
def l11 : List Sq := 38 :: l12
def l10 : List Sq := 39 :: l11
def l9 : List Sq := 21 :: l10
def l8 : List Sq := 47 :: l9
def l7 : List Sq := 32 :: l8
def l6 : List Sq := 31 :: l7
def l5 : List Sq := 48 :: l6
def l4 : List Sq := 49 :: l5
def l3 : List Sq := 57 :: l4
def l2 : List Sq := 14 :: l3
def l1 : List Sq := 15 :: l2
def l0 : List Sq := 6 :: l1

theorem T_ok : T.ok = true := by decide +kernel
theorem K0_ok : toksOK T K0 = true := by decide +kernel
theorem K1_ok : toksOK T K1 = true := by decide +kernel
theorem K2_ok : toksOK T K2 = true := by decide +kernel
theorem K3_ok : toksOK T K3 = true := by decide +kernel
theorem K4_ok : toksOK T K4 = true := by decide +kernel
theorem K5_ok : toksOK T K5 = true := by decide +kernel
theorem K6_ok : toksOK T K6 = true := by decide +kernel
theorem K7_ok : toksOK T K7 = true := by decide +kernel
theorem K8_ok : toksOK T K8 = true := by decide +kernel
theorem K9_ok : toksOK T K9 = true := by decide +kernel
theorem K10_ok : toksOK T K10 = true := by decide +kernel
theorem K11_ok : toksOK T K11 = true := by decide +kernel
theorem K12_ok : toksOK T K12 = true := by decide +kernel
theorem K13_ok : toksOK T K13 = true := by decide +kernel
theorem K14_ok : toksOK T K14 = true := by decide +kernel

end Chess.Low
