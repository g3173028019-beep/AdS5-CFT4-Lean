import AdS5CFT4.Moduli.CoulombTenDot
/-! Actual complexified three-root cubic color channel evaluated
at the origin of the original continuum plane jets. The raw
vertex is the polarization of the literal tr(L·[a,a]) term;
the color coefficient is derived from the actual matrix units. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge Matrix ScalarPhoton LandauW Complex Finset
open scoped BigOperators

theorem ev_bracket {N:ℕ}(A B:Colour N Smooth):
    evColour 0 (Gauge.bracket A B)=Gauge.bracket (evColour 0 A) (evColour 0 B):=by
  simp only [Gauge.bracket,map_sub,map_mul]

theorem complex_bracket_smul {N:ℕ}(a b:ℂ)(A B:Color N):
    Gauge.bracket (a • A) (b • B)=(a*b) • Gauge.bracket A B:=by
  simp only [Gauge.bracket,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm b a,smul_sub]

theorem color_cyclic {N:ℕ}(a b c:Fin N)(h:b≠a):
    pair (rootUnit a b) (Gauge.bracket (rootUnit b c) (rootUnit c a))=1:=
  DistanceGeometry.root_color_triangle b c a h

theorem color_cyclic_reverse {N:ℕ}(a b c:Fin N)(h:b≠a):
    pair (rootUnit a b) (Gauge.bracket (rootUnit c a) (rootUnit b c))= -1:=by
  rw [show Gauge.bracket (rootUnit c a) (rootUnit b c)=
      -(Gauge.bracket (rootUnit b c) (rootUnit c a)) by unfold Gauge.bracket;abel,
    pair_symm,pair_neg_left,pair_symm,color_cyclic a b c h]

def mixedSlot {N:ℕ}(x:Positions N)(A B C:Bosons N Smooth)(i j:Label):Smooth:=
    pair (tangentTensor continuum (rootVacuum x) A i j)
      (Gauge.bracket (B i) (C j)+Gauge.bracket (C i) (B j))

theorem actual_cyclic_slot {N:ℕ}(x:Positions N)(a b c:Fin N)(h:b≠a)
    (p q r:V4)(u v w:Cov10)(i j:Label):
    ev 0 (mixedSlot x (rootWave a b p u) (rootWave b c q v) (rootWave c a r w) i j)=
      Complex.I*(wedge10 (fullMomentum x a b p) u i j:ℂ)*(wedge10 v w i j:ℂ):=by
  unfold mixedSlot
  rw [ev_pair,map_add,ev_bracket,ev_bracket,actual_root_linear_curvature,
    actual_wave_value,actual_wave_value,actual_wave_value,actual_wave_value]
  simp only [complex_bracket_smul,pair_smul_left,pair_add_right,pair_smul_right,color_cyclic a b c h,
    color_cyclic_reverse a b c h]
  unfold wedge10
  push_cast
  ring

def cyclicTerm {N:ℕ}(x:Positions N)(A B C:Bosons N Smooth):Smooth:=
    ∑i:Label,∑j:Label,const ((weight10 i*weight10 j:ℝ):ℂ)*mixedSlot x A B C i j

theorem actual_cyclic_term {N:ℕ}(x:Positions N)(a b c:Fin N)(h:b≠a)
    (p q r:V4)(u v w:Cov10):
    ev 0 (cyclicTerm x (rootWave a b p u) (rootWave b c q v) (rootWave c a r w))=
      Complex.I*(wedgePair10 (fullMomentum x a b p) u v w:ℂ):=by
  unfold cyclicTerm wedgePair10
  simp_rw [map_sum,map_mul,eval_const,actual_cyclic_slot x a b c h]
  push_cast
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def cubeVertex(P Q R u v w:Cov10):ℝ:=
    dot10 u v*dot10 (P-Q) w+dot10 v w*dot10 (Q-R) u+dot10 w u*dot10 (R-P) v

def rawThree {N:ℕ}(x:Positions N)(A B C:Bosons N Smooth):Smooth:=
    cyclicTerm x A B C+cyclicTerm x B C A+cyclicTerm x C A B

theorem actual_three_vertex {N:ℕ}(x:Positions N)(a b c:Fin N)
    (hab:b≠a)(hbc:c≠b)(hca:a≠c)(p q r:V4)(u v w:Cov10):
    ev 0 (rawThree x (rootWave a b p u) (rootWave b c q v) (rootWave c a r w))=
      -2*Complex.I*(cubeVertex (fullMomentum x a b p) (fullMomentum x b c q)
        (fullMomentum x c a r) u v w:ℂ):=by
  unfold rawThree
  simp only [map_add,actual_cyclic_term x a b c hab,actual_cyclic_term x b c a hbc,
    actual_cyclic_term x c a b hca,actual_wedgePair]
  unfold cubeVertex
  simp only [dot10_sub_left]
  rw [dot10_symm u w,dot10_symm v u,dot10_symm w v]
  push_cast
  ring

#print axioms actual_cyclic_slot
#print axioms actual_three_vertex
end AdS5CFT4.Moduli.CoulombLongitudinal
