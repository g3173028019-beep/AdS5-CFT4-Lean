import AdS5CFT4.Protected.CompactBFSL2Mass

/-! Actual constant-τ 10d field equation in the compact real basis.
G3 is proportional to (dC−τ dB); in the prior canonical convention
P=β[b+i/y(c−x b)], y=Imτ, x=Reτ, up to an irrelevant fixed common
complex rescaling. This is a local two-form fluctuation on the same
IIB five-form background. We use the given 10d linearized equation,
actual derivative and Hodge identities, not a postulated mass matrix. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Finset Matrix UpperHalfPlane
open scoped BigOperators MatrixGroups UpperHalfPlane

def axionShift(τ:ℍ)(b c:RealField):RealField:=mixField 1 (-τ.re) c b
lemma actual_mixed_hodge(L:ℝ)(p:ℕ)(t s:ℝ)(b c:RealField):
 starR L p (mixField t s c b)=mixField t s (starR L p c) (starR L p b):=by
 funext x I;unfold starR mixField;ring
lemma actual_shifted_curl(τ:ℍ)(b c:RealField)
 (hb:∀y I,DifferentiableAt ℝ (fun y=>b y I) y)(hc:∀y I,DifferentiableAt ℝ (fun y=>c y I) y):
 dR (axionShift τ b c)=mixField 1 (-τ.re) (dR c) (dR b):=by
 funext x I;exact congrFun (actual_mixed_curl 1 (-τ.re) c b x (hc x) (hb x)) I
lemma actual_shifted_hodge(L:ℝ)(τ:ℍ)(b c:RealField)
 (hb:∀y I,DifferentiableAt ℝ (fun y=>b y I) y)(hc:∀y I,DifferentiableAt ℝ (fun y=>c y I) y):
 starR L 3 (dR (axionShift τ b c))=mixField 1 (-τ.re) (starR L 3 (dR c)) (starR L 3 (dR b)):=by
 rw [actual_shifted_curl τ b c hb hc,actual_mixed_hodge]
lemma actual_shifted_dd(L:ℝ)(τ:ℍ)(b c:RealField)(x:Chart)
 (hb:∀y I,DifferentiableAt ℝ (fun y=>b y I) y)(hc:∀y I,DifferentiableAt ℝ (fun y=>c y I) y)
 (hSb:∀y I,DifferentiableAt ℝ (fun y=>starR L 3 (dR b) y I) y)
 (hSc:∀y I,DifferentiableAt ℝ (fun y=>starR L 3 (dR c) y I) y):
 dR (starR L 3 (dR (axionShift τ b c))) x=mixField 1 (-τ.re) (dR (starR L 3 (dR c))) (dR (starR L 3 (dR b))) x:=by
 rw [actual_shifted_hodge L τ b c hb hc,actual_mixed_curl _ _ _ _ _ (hSc x) (hSb x)]

def physicalP(α:ℝ)(τ:ℍ)(b c:RealField):Field:=compactPair (β α) (1/τ.im) b (axionShift τ b c)

theorem actual_constant_tau_EOM{L α:ℝ}(hL:0<L)(hα:0<α)(A:ℝ)(τ:ℍ)(b c:RealField)(x:Chart)(I:Slot)(hI:I.card=3)
 (h:∀y,smoothAt (physicalP α τ b c) y)
 (hAB:smoothAt (starFieldA L 3 (d5 (physicalP α τ b c))) x)
 (hBB:smoothAt (starFieldA L 2 (physicalP α τ b c)) x)
 (hb:∀y J,DifferentiableAt ℝ (fun y=>b y J) y)
 (hc:∀y J,DifferentiableAt ℝ (fun y=>c y J) y)
 (hSb:∀y J,DifferentiableAt ℝ (fun y=>starR L 3 (dR b) y J) y)
 (hSc:∀y J,DifferentiableAt ℝ (fun y=>starR L 3 (dR c) y J) y)
 (E:d10 (starG L (physicalP α τ b c) (selectedY 0)) (x,basepoint) I univ=
   Complex.I*rrMagneticWedge L (physicalP α τ b c) (selectedY 0) (x,basepoint) I):
 kineticMatrix A τ *ᵥ ![dR (starR L 3 (dR b)) x I,dR (starR L 3 (dR c)) x I]=
 (A*(4/L)) • (symplectic *ᵥ ![dR b x I,dR c x I]):=by
 have hg:0<1/τ.im:=by positivity
 have hχ:∀y J,DifferentiableAt ℝ (fun y=>axionShift τ b c y J) y:=by
  intro y J;unfold axionShift mixField;exact ((hc y J).const_mul 1).add ((hb y J).const_mul (-τ.re))
 have hSχ:∀y J,DifferentiableAt ℝ (fun y=>starR L 3 (dR (axionShift τ b c)) y J) y:=by
  intro y J;rw [actual_shifted_hodge L τ b c hb hc];unfold mixField
  exact ((hSc y J).const_mul 1).add ((hSb y J).const_mul (-τ.re))
 have T:=actual_ten_zero_reduced hL (physicalP α τ b c) x hAB hBB I hI E
 obtain ⟨R,J⟩:=compact_EOM_project hα hg b (axionShift τ b c) x I h hAB hb hχ hSb hSχ T
 rw [actual_shifted_curl τ b c hb hc] at R
 rw [actual_shifted_dd L τ b c x hb hc hSb hSc] at J
 unfold mixField at R J
 simp only [one_mul] at R J
 funext j;fin_cases j
 · simp [kineticMatrix,symplectic,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
   linear_combination (norm := field_simp [τ.im_pos.ne'] <;>ring) A*τ.im*R-A*τ.re*J
 · simp [kineticMatrix,symplectic,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
   linear_combination A*J
#print axioms actual_shifted_dd
#print axioms actual_constant_tau_EOM
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
