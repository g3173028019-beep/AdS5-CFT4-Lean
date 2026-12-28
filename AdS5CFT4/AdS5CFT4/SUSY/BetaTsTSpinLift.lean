import AdS5CFT4.SUSY.TwistSpatialRotor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Actual spin isometry lifts for the Lunin–Maldacena real β
deformation. Source hep-th/0502086 and 1805.00948v2
Eqs.4.34–4.37: φ=(ψ−ϕ₁, ψ+ϕ₁+ϕ₂, ψ−ϕ₂).
The already checked Spin(6) half-angle action rotates each genuine
ambient 2-plane through minus the indicated angle. Our Lie
generator has the corresponding common sign; zero is invariant
under that sign. Standard physical input: Kosmann derivative on
an isometry is the infinitesimal lifted spin action; T-duality
preserves its direction-independent supergravity spinors.
We independently compute those infinitesimal rotations. -/
noncomputable section
open Real Matrix BigOperators
namespace AdS5CFT4.SUSY.BetaSUSY
open SpatialTwist IIBSpin

def relPath(i j:Fin 3)(t:ℝ)(v:V4):V4:=rotor i (-t) *ᵥ (rotor j t *ᵥ v)
def relative(i j:Fin 3):M:=(1/2:ℂ) • (rB j-rB i)
def rel1:M:=relative 0 1
def rel2:M:=relative 2 1
lemma rotor_apply(i:Fin 3)(t:ℝ)(v:V4):
 rotor i t *ᵥ v=cos (t/2) • v+sin (t/2) • (rB i *ᵥ v):=by
 simp only [rotor,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
 rfl
lemma path_expansion(i j:Fin 3)(t:ℝ)(v:V4):
 relPath i j t v=cos (t/2)^2 • v+
  (cos (t/2)*sin (t/2)) • ((rB j-rB i) *ᵥ v)-
  sin (t/2)^2 • (rB i *ᵥ (rB j *ᵥ v)):=by
 rw [relPath,rotor_apply,rotor_apply,neg_div,cos_neg,sin_neg,Matrix.mulVec_add,
  Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.sub_mulVec]
 module
lemma half_cos:HasDerivAt (fun t:ℝ=>cos (t/2)) 0 0:=by
 have H:HasDerivAt (fun t:ℝ=>t/2) (1/2) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).div_const 2
 simpa using H.cos
lemma half_sin:HasDerivAt (fun t:ℝ=>sin (t/2)) (1/2) 0:=by
 have H:HasDerivAt (fun t:ℝ=>t/2) (1/2) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).div_const 2
 simpa using H.sin
theorem relative_actual_jet(i j:Fin 3)(v:V4):
 HasDerivAt (fun t=>relPath i j t v) (relative i j *ᵥ v) 0:=by
 simp_rw [path_expansion]
 have c:HasDerivAt (fun t:ℝ=>cos (t/2)^2) 0 0:=by
  convert half_cos.pow 2 using 1; norm_num
 have s:HasDerivAt (fun t:ℝ=>sin (t/2)^2) 0 0:=by
  convert half_sin.pow 2 using 1; norm_num
 have cs:HasDerivAt (fun t:ℝ=>cos (t/2)*sin (t/2)) (1/2) 0:=by
  convert half_cos.mul half_sin using 1; norm_num
 have H:=((c.smul_const v).add (cs.smul_const ((rB j-rB i) *ᵥ v))).sub (s.smul_const (rB i *ᵥ (rB j *ᵥ v)))
 convert H using 1
 simp [relative,Matrix.smul_mulVec,RCLike.real_smul_eq_coe_smul (K:=ℂ)]

def diagonal:M:=(1/2:ℂ) • (rB 0+rB 1+rB 2)
lemma diagonal_eigen(s t:Bool):diagonal *ᵥ basis s t=(Complex.I*SpatialTwist.q s t) • basis s t:=by
 rw [diagonal,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.add_mulVec,weight_eigen,weight_eigen,weight_eigen]
 have H:SpatialTwist.q s t=(weights s t 0+weights s t 1+weights s t 2)/2:=by
  unfold SpatialTwist.q
  rw [Fin.sum_univ_three]
 rw [H]
 module

#print axioms path_expansion
#print axioms relative_actual_jet
#print axioms diagonal_eigen
end AdS5CFT4.SUSY.BetaSUSY
