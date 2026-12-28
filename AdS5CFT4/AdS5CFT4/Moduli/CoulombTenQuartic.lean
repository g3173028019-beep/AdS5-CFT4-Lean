import AdS5CFT4.Moduli.CoulombTenCubic
/-! The actual four-root ordered quartic color channel with
four distinct colors. The nonadjacent bracket vanishes,
not an imposed color-ordered Feynman rule. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge Matrix ScalarPhoton LandauW Finset
open scoped BigOperators

def mixedBracket {N:ℕ}(A B:Bosons N Smooth)(i j:Label):Colour N Smooth:=
    Gauge.bracket (A i) (B j)+Gauge.bracket (B i) (A j)

theorem mixed_bracket_root {N:ℕ}(a b c d:Fin N)(p q:V4)(u v:Cov10)(i j:Label):
    evColour 0 (mixedBracket (rootWave a b p u) (rootWave c d q v) i j)=
      (wedge10 u v i j:ℂ) • Gauge.bracket (rootUnit a b) (rootUnit c d):=by
  unfold mixedBracket
  rw [map_add,ev_bracket,ev_bracket,actual_wave_value,actual_wave_value,actual_wave_value,actual_wave_value]
  simp only [complex_bracket_smul]
  rw [show Gauge.bracket (rootUnit c d) (rootUnit a b)= -(Gauge.bracket (rootUnit a b) (rootUnit c d)) by
    unfold Gauge.bracket;abel,smul_neg,←sub_eq_add_neg,←sub_smul]
  congr 1
  unfold wedge10
  push_cast
  ring

theorem adjacent_root {N:ℕ}(a b c:Fin N)(h:a≠c):
    Gauge.bracket (rootUnit a b) (rootUnit b c)=rootUnit a c:=by
  unfold Gauge.bracket rootUnit
  rw [Matrix.single_mul_single_same,one_mul,Matrix.single_mul_single_of_ne (1:ℂ) b c a h.symm 1,sub_zero]

theorem disjoint_root {N:ℕ}(a b c d:Fin N)(h:b≠c)(h':d≠a):
    Gauge.bracket (rootUnit a b) (rootUnit c d)=0:=by
  unfold Gauge.bracket rootUnit
  rw [Matrix.single_mul_single_of_ne (1:ℂ) a b c h 1,
      Matrix.single_mul_single_of_ne (1:ℂ) c d a h' 1,sub_zero]

theorem pair_opposite_root {N:ℕ}(a b:Fin N):
    pair (rootUnit a b) (rootUnit b a)=1:=by
  unfold pair rootUnit
  rw [Matrix.single_mul_single_same,one_mul,Matrix.trace_single_eq_same]

def quarticSlot {N:ℕ}(A B C D:Bosons N Smooth)(i j:Label):Smooth:=
    pair (mixedBracket A B i j) (mixedBracket C D i j)+
    pair (mixedBracket A C i j) (mixedBracket B D i j)+
    pair (mixedBracket A D i j) (mixedBracket B C i j)

theorem actual_quartic_slot {N:ℕ}(a b c d:Fin N)(hac:a≠c)(hbd:b≠d)(hbc:b≠c)(hda:d≠a)
    (p q r s:V4)(u v w z:Cov10)(i j:Label):
    ev 0 (quarticSlot (rootWave a b p u) (rootWave b c q v) (rootWave c d r w)
      (rootWave d a s z) i j)=
      ((wedge10 u v i j*wedge10 w z i j-wedge10 u z i j*wedge10 v w i j:ℝ):ℂ):=by
  unfold quarticSlot
  simp only [map_add,ev_pair,mixed_bracket_root]
  rw [adjacent_root a b c hac,adjacent_root c d a hac.symm,
    disjoint_root a b c d hbc hda,
    show Gauge.bracket (rootUnit a b) (rootUnit d a)= -(rootUnit d b) by
      rw [show Gauge.bracket (rootUnit a b) (rootUnit d a)=
        -(Gauge.bracket (rootUnit d a) (rootUnit a b)) by unfold Gauge.bracket;abel,
        adjacent_root d a b hbd.symm],
    adjacent_root b c d hbd]
  simp only [pair_smul_left,pair_smul_right,pair_opposite_root,smul_zero,pair_neg_left,
    smul_neg,zero_mul,mul_zero,add_zero,mul_one]
  rw [show pair 0 (Gauge.bracket (rootUnit b c) (rootUnit d a))=0 by simp [pair]]
  push_cast
  ring

def orderedContact(u v w z:Cov10):ℝ:=
    2*dot10 u w*dot10 v z-dot10 u v*dot10 w z-dot10 u z*dot10 v w

def rawFour {N:ℕ}(A B C D:Bosons N Smooth):Smooth:=
    ∑i:Label,∑j:Label,const ((weight10 i*weight10 j:ℝ):ℂ)*quarticSlot A B C D i j

theorem actual_ordered_contact {N:ℕ}(a b c d:Fin N)(hac:a≠c)(hbd:b≠d)(hbc:b≠c)(hda:d≠a)
    (p q r s:V4)(u v w z:Cov10):
    ev 0 (rawFour (rootWave a b p u) (rootWave b c q v) (rootWave c d r w) (rootWave d a s z))=
      (2*orderedContact u v w z:ℝ):=by
  unfold rawFour
  simp_rw [map_sum,map_mul,eval_const,actual_quartic_slot a b c d hac hbd hbc hda p q r s u v w z]
  have E:(∑i:Label,∑j:Label,((weight10 i*weight10 j:ℝ):ℂ)*
      ((wedge10 u v i j*wedge10 w z i j-wedge10 u z i j*wedge10 v w i j:ℝ):ℂ))=
      (wedgePair10 u v w z-wedgePair10 u z v w:ℝ):=by
    unfold wedgePair10
    push_cast
    simp only [mul_sub,sum_sub_distrib,mul_assoc]
  rw [E,actual_wedgePair,actual_wedgePair]
  unfold orderedContact
  rw [dot10_symm z w,dot10_symm z v]
  push_cast
  ring

#print axioms actual_quartic_slot
#print axioms actual_ordered_contact
end AdS5CFT4.Moduli.CoulombLongitudinal
