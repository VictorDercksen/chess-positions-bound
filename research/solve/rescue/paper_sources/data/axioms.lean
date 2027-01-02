import ChessSolve
import ChessSolve.Solver
open Chess Chess.Box
#print axioms holds_iff
#print axioms draw_iff
#print axioms not_both
#print axioms WinsD.wins
#print axioms Wins.length_lt
#print axioms box_sound
#print axioms lost_sound
#print axioms Entry.sound
#print axioms library_sound
#print axioms Bare.not_wins
#print axioms corner_draw
#print axioms mate_possible
#print axioms enclosedW_sound
#print axioms enclosedB_sound
#print axioms queen_mate
#print axioms corners
#print axioms accept_sound
#print axioms solve_sound
#print axioms pos1
#print axioms pos100
#eval (library.length, enclosedW.length, enclosedB.length, tableW.length + tableB.length)
