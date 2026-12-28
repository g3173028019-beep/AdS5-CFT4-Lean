import AdS5CFT4.Moduli.CoulombTenCubicOriginal
import AdS5CFT4.Moduli.CoulombTenQuartic
/-! Exact original quartic matrix commutator polynomial
polarization. The six products whose four independent
amplitude labels each occur once are precisely the three
unordered partitions and their reversed traces. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge Matrix LandauW

theorem smooth_bracket_smul {N:ℕ}(a b:Smooth)(A B:Colour N Smooth):
    Gauge.bracket (a • A) (b • B)=(a*b) • Gauge.bracket A B:=by
  simp only [Gauge.bracket,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,mul_comm b a]

def fourShift {N:ℕ}(A B C D:Bosons N Smooth)(a b c d:Smooth)(i:Label):Colour N Smooth:=
    a • A i+b • B i+c • C i+d • D i

theorem literal_four_bracket {N:ℕ}(A B C D:Bosons N Smooth)(a b c d:Smooth)(i j:Label):
    Gauge.bracket (fourShift A B C D a b c d i) (fourShift A B C D a b c d j)=
      a^2 • Gauge.bracket (A i) (A j)+b^2 • Gauge.bracket (B i) (B j)+
      c^2 • Gauge.bracket (C i) (C j)+d^2 • Gauge.bracket (D i) (D j)+
      (a*b) • mixedBracket A B i j+(a*c) • mixedBracket A C i j+
      (a*d) • mixedBracket A D i j+(b*c) • mixedBracket B C i j+
      (b*d) • mixedBracket B D i j+(c*d) • mixedBracket C D i j:=by
  unfold fourShift mixedBracket
  simp only [bracket_add_left,bracket_add_right,smooth_bracket_smul,pow_two,smul_add]
  module

theorem selected_quartic_pairing {N:ℕ}(A B C D:Bosons N Smooth)(a b c d:Smooth)(i j:Label):
    pair ((a*b) • mixedBracket A B i j) ((c*d) • mixedBracket C D i j)+
    pair ((c*d) • mixedBracket C D i j) ((a*b) • mixedBracket A B i j)+
    pair ((a*c) • mixedBracket A C i j) ((b*d) • mixedBracket B D i j)+
    pair ((b*d) • mixedBracket B D i j) ((a*c) • mixedBracket A C i j)+
    pair ((a*d) • mixedBracket A D i j) ((b*c) • mixedBracket B C i j)+
    pair ((b*c) • mixedBracket B C i j) ((a*d) • mixedBracket A D i j)=
      2*a*b*c*d*quarticSlot A B C D i j:=by
  unfold quarticSlot
  simp only [pair_smul_left,pair_smul_right]
  rw [pair_symm (mixedBracket C D i j) (mixedBracket A B i j),
    pair_symm (mixedBracket B D i j) (mixedBracket A C i j),
    pair_symm (mixedBracket B C i j) (mixedBracket A D i j)]
  ring

#print axioms literal_four_bracket
#print axioms selected_quartic_pairing
end AdS5CFT4.Moduli.CoulombLongitudinal
