import AdS5CFT4.Protected.GiantFermionKappa
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! At the maximal giant the polar angle is singular, but the
two normal directions are regular real Cartesian coordinates.
Their co-rotating orthonormal frame gives an actual spin connection,
not an arbitrarily assigned chemical potential. The original worldvolume
time is the dimensionless Lorentz global time τ=t/L. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFermion
open AdS5CFT4.SUSY.IIBSpin
open Matrix Finset Real

abbrev E6:=Fin 6→ℝ
def dot6(x y:E6):ℝ:=∑i,x i*y i
def equator(q:Fin 4→ℝ):E6:=![q 0,q 1,q 2,q 3,0,0]
def n1(t:ℝ):E6:=![0,0,0,0,cos t,sin t]
def n2(t:ℝ):E6:=![0,0,0,0,-sin t,cos t]

lemma equator_n1(q:Fin 4→ℝ)(t:ℝ):dot6 (equator q) (n1 t)=0:=by simp [dot6,equator,n1,Fin.sum_univ_succ]
lemma equator_n2(q:Fin 4→ℝ)(t:ℝ):dot6 (equator q) (n2 t)=0:=by simp [dot6,equator,n2,Fin.sum_univ_succ]
lemma n1_unit(t:ℝ):dot6 (n1 t) (n1 t)=1:=by
 simp [dot6,n1,Fin.sum_univ_succ]
 nlinarith only [sin_sq_add_cos_sq t]
lemma n2_unit(t:ℝ):dot6 (n2 t) (n2 t)=1:=by
 simp [dot6,n2,Fin.sum_univ_succ]
 nlinarith only [sin_sq_add_cos_sq t]
lemma n1_n2(t:ℝ):dot6 (n1 t) (n2 t)=0:=by
 simp [dot6,n1,n2,Fin.sum_univ_succ];ring
lemma n2_n1(t:ℝ):dot6 (n2 t) (n1 t)=0:=by
 simp [dot6,n1,n2,Fin.sum_univ_succ];ring

lemma n1_jet(a:Fin 6)(t:ℝ):HasDerivAt (fun b=>n1 b a) (n2 t a) t:=by
 fin_cases a <;>simp only [n1,n2,Matrix.cons_val_zero,Matrix.cons_val_succ]
 all_goals first | exact hasDerivAt_const _ _ | exact Real.hasDerivAt_cos _ | exact Real.hasDerivAt_sin _

lemma n2_jet(a:Fin 6)(t:ℝ):HasDerivAt (fun b=>n2 b a) (-n1 t a) t:=by
 fin_cases a <;>simp only [n1,n2,Matrix.cons_val_zero,Matrix.cons_val_succ,neg_zero]
 all_goals first | exact hasDerivAt_const _ _ | exact (Real.hasDerivAt_sin _).neg | exact Real.hasDerivAt_cos _

/-- Levi-Civita projection for the physical embedded unit S5. The
 normal connection here is the normal part of the tangential ambient
 derivative, evaluated on the equator. -/
def tangentProjection(q:Fin 4→ℝ)(v:E6):E6:=v-dot6 (equator q) v • equator q
lemma proj_n1(q:Fin 4→ℝ)(t:ℝ):tangentProjection q (n1 t)=n1 t:=by
 simp [tangentProjection,equator_n1]
lemma proj_n2(q:Fin 4→ℝ)(t:ℝ):tangentProjection q (n2 t)=n2 t:=by
 simp [tangentProjection,equator_n2]
lemma proj_neg_n1(q:Fin 4→ℝ)(t:ℝ):tangentProjection q (-n1 t)= -n1 t:=by
 have H:dot6 (equator q) (-n1 t)=0:=by
  unfold dot6
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  change -dot6 (equator q) (n1 t)=0
  rw [equator_n1,neg_zero]
 simp [tangentProjection,H]

def nn(i:Fin 2)(t:ℝ):E6:=if i=0 then n1 t else n2 t
def nnDot(i:Fin 2)(t:ℝ):E6:=if i=0 then n2 t else -n1 t

theorem nn_measured_jet(i:Fin 2)(a:Fin 6)(t:ℝ):
 HasDerivAt (fun b=>nn i b a) (nnDot i t a) t:=by
 fin_cases i <;>simp [nn,nnDot,n1_jet,n2_jet]

/-- ω_ij=<n_i,∇_t n_j>, in the actual rotating normal frame. -/
def omega(q:Fin 4→ℝ)(t:ℝ)(i j:Fin 2):ℝ:=dot6 (nn i t) (tangentProjection q (nnDot j t))
lemma dot6_neg(x y:E6):dot6 x (-y)= -dot6 x y:=by
 simp [dot6,Finset.sum_neg_distrib]

theorem measured_connection(q:Fin 4→ℝ)(t:ℝ):
 omega q t 0 0=0 ∧ omega q t 1 1=0 ∧ omega q t 0 1= -1 ∧ omega q t 1 0=1:=by
 simp [omega,nn,nnDot,proj_n2,proj_neg_n1,dot6_neg,n1_n2,n2_unit,n2_n1,n1_unit]

def normalGamma(i:Fin 2):M32:=if i=0 then S 3 else S 4
def normalSpinConnection(q:Fin 4→ℝ)(t:ℝ):M32:=
 (1/4:ℂ) • ∑i:Fin 2,∑j:Fin 2,(omega q t i j:ℂ) • (normalGamma i*normalGamma j)

theorem actual_spin_connection(q:Fin 4→ℝ)(t:ℝ):
 normalSpinConnection q t= -(1/2:ℂ) • normalB:=by
 have ⟨a,b,c,d⟩:=measured_connection q t
 simp only [normalSpinConnection,Fin.sum_univ_two,a,b,c,d,Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,zero_smul,one_smul,zero_add,add_zero,normalGamma,if_pos rfl,if_true]
 rw [show (if (1:Fin 2)=0 then S 3 else S 4)=S 4 by rw [if_neg (by decide)],S_anti (by decide:(4:Fin 5)≠3)]
 unfold normalB
 module

/-- Actual RR contribution and actual rotating spin connection give
 one-half of the normal Clifford generator; no Schur time twist. -/
theorem corotating_RR_normal(q:Fin 4→ℝ)(t:ℝ)(v:V32)(h:chirality *ᵥ v=v)(Dv:V32):
 (unprojected (Dv+(T*normalSpinConnection q t) *ᵥ v,contractedRR 4 *ᵥ v)).1=
 Dv+(1/2:ℂ) • ((T*normalB) *ᵥ v):=by
 rw [real_RR_projected 4 v h,actual_spin_connection,mul_smul_comm,Matrix.smul_mulVec]
 norm_num
 module

#print axioms nn_measured_jet
#print axioms measured_connection
#print axioms actual_spin_connection
#print axioms corotating_RR_normal
end AdS5CFT4.Protected.GiantFermion
