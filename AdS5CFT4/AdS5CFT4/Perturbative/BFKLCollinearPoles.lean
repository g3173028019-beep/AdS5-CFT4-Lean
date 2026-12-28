import AdS5CFT4.Perturbative.BFKLMellinStrip
import AdS5CFT4.Perturbative.BFKLSpectralPeriods

/-! # Physical-strip meromorphic characteristic, not a fitted analytic continuation

Fold the actual real Mellin kernel and isolate the genuine 1/γ exponential.
Every remaining shell is a positive cosh deficit with a measured Laplace
period. The result gives both collinear poles and the first ζ(3) correction,
with an honest all-strip remainder rather than a symbolic divergent series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.Collinear
open Real Filter MeasureTheory Set
set_option linter.unusedSimpArgs false

def level (n:ℕ):ℝ:=(n:ℝ)+1
def stripBand (h γ:ℝ):=2*γ^2/(h*(h^2-γ^2))
def term (γ:ℝ) (n:ℕ) (x:ℝ):=4*exp (-(2*level n)*x)*(cosh (2*γ*x)-1)
def stripCoeff (γ:ℝ):=1/γ+∑'n,stripBand (level n) γ

theorem lap0 {a:ℝ} (A:0<a):IntegrableOn (fun x=>exp (-a*x)) (Ioi (0:ℝ)) ∧
    (∫x in Ioi (0:ℝ),exp (-a*x))=1/a:=by
  refine ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr A) _,?_⟩
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr A)];simp

theorem strip_period {γ:ℝ} (G:0<γ) (H:γ<1) (n:ℕ):
    IntegrableOn (term γ n) (Ioi 0) ∧ (∫x in Ioi (0:ℝ),term γ n x)=stripBand (level n) γ:=by
  let h:=level n;have A:1≤h:=by unfold h level;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have P:0<2*(h-γ):=by linarith
  have Q:0<2*(h+γ):=by linarith
  have R:0<2*h:=by linarith
  have W:term γ n=fun x=>2*exp (-(2*(h-γ))*x)+2*exp (-(2*(h+γ))*x)-4*exp (-(2*h)*x):=by
    funext x;unfold term;rw [cosh_eq,show -((2*(h-γ)))*x= -(2*h)*x+2*γ*x by ring,exp_add,
      show -(2*(h+γ))*x= -(2*h)*x+ -(2*γ*x) by ring,exp_add];change _=2*(exp (-(2*level n)*x)*_)+2*(exp (-(2*level n)*x)*_)-4*exp (-(2*level n)*x)
    ring
  obtain ⟨I,X⟩:=lap0 P;obtain ⟨J,Y⟩:=lap0 Q;obtain ⟨K,Z⟩:=lap0 R
  have L:IntegrableOn (fun x=>2*exp (-(2*(h-γ))*x)+2*exp (-(2*(h+γ))*x)) (Ioi 0):=(I.const_mul 2).add (J.const_mul 2)
  rw [W];refine ⟨L.sub (K.const_mul _),?_⟩
  rw [integral_sub L (K.const_mul _),integral_add (I.const_mul _) (J.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,X,Y,Z]
  change _=stripBand h γ;unfold stripBand
  rw [show h^2-γ^2=(h-γ)*(h+γ) by ring]
  field_simp [show h≠0 by linarith,show h-γ≠0 by linarith,show h+γ≠0 by linarith];ring

theorem bands_range {γ:ℝ} (G:0<γ) (H:γ<1) (n:ℕ):
    0≤stripBand (level n) γ ∧ stripBand (level n) γ≤ (2*γ^2/(1-γ^2))*Konishi.zTerm 3 n:=by
  let h:=level n;have h1:1≤h:=by unfold h level;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have A:0<1-γ^2:=by nlinarith [mul_pos G (sub_pos.mpr H)]
  have B:0<h^2-γ^2:=by nlinarith [sq_nonneg (h-1)]
  change 0≤2*γ^2/(h*(h^2-γ^2)) ∧ 2*γ^2/(h*(h^2-γ^2))≤2*γ^2/(1-γ^2)*(1/h^3)
  refine ⟨by positivity,?_⟩
  field_simp [show 0<h by linarith,A,B]
  nlinarith [mul_nonneg (sq_nonneg γ) (by nlinarith [sq_nonneg (h-1)]:0≤h^2-1)]

theorem bands_sum {γ:ℝ} (G:0<γ) (H:γ<1):Summable (fun n=>stripBand (level n) γ):=
  Summable.of_nonneg_of_le (fun n=>(bands_range G H n).1) (fun n=>(bands_range G H n).2)
    (((Konishi.zsum (s:=3) (by norm_num)).mul_left (2*γ^2/(1-γ^2))).summable)

theorem geom_rem (γ:ℝ) {x:ℝ} (X:0<x):
    HasSum (fun n=>term γ n x) (rem γ x):=by
  have N:exp (-2*x)<1:=exp_lt_one_iff.mpr (by linarith)
  have A:=(hasSum_geometric_of_lt_one (exp_pos _).le N).mul_left (4*exp (-2*x)*(cosh (2*γ*x)-1))
  rw [show rem γ x=(4*exp (-2*x)*(cosh (2*γ*x)-1))*(1-exp (-2*x))⁻¹ by rfl]
  apply A.congr_fun;intro n;unfold term level
  rw [←exp_natCast_mul,show -(2*((n:ℝ)+1))*x= -2*x+n*(-2*x) by ring,exp_add];ring

theorem actual_mellin {γ:ℝ} (G:0<γ) (H:γ<1):
    Integrable (dipole (powerTest (2*γ-1))) ∧
    (∫z:ℂ,dipole (powerTest (2*γ-1)) z)/(2*π)=stripCoeff γ:=by
  obtain ⟨I,V⟩:=plane_strip G H
  have A (n:ℕ):IntegrableOn (term γ n) (Ioi 0):=(strip_period G H n).1
  have B (n:ℕ): (∫x in Ioi (0:ℝ),‖term γ n x‖)=stripBand (level n) γ:=by
    rw [←(strip_period G H n).2];apply integral_congr_ae;filter_upwards with x
    exact Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_cosh _)))
  have N:Summable (fun n:ℕ=>∫u in Ioi (0:ℝ),‖term γ n u‖):=by simp_rw [B];exact bands_sum G H
  have E:(fun x=>∑'n,term γ n x)=ᵐ[volume.restrict (Ioi 0)]rem γ:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x h;exact (geom_rem _ h).tsum_eq
  have Q:(∫u in Ioi (0:ℝ),rem γ u)=∑'n,stripBand (level n) γ:=by
    rw [←integral_congr_ae E,←integral_tsum_of_summable_integral_norm A N];simp_rw [(strip_period G H _).2]
  have J:IntegrableOn (rem γ) (Ioi 0):=by
    apply Integrable.of_integral_ne_zero;rw [Q]
    have P:0<1-γ^2:=by nlinarith [mul_pos G (sub_pos.mpr H)]
    have T:0<stripBand (level 0) γ:=by simpa [stripBand,level] using (div_pos (by positivity:0<2*γ^2) P)
    exact (lt_of_lt_of_le T ((bands_sum G H).le_tsum 0 (fun n _=>(bands_range G H n).1))).ne'
  refine ⟨I,V.trans ?_⟩;unfold colShell stripCoeff
  rw [integral_add ((lap0 (mul_pos two_pos G)).1.const_mul 2) J,integral_const_mul,(lap0 (mul_pos two_pos G)).2,Q]
  ring

end AdS5CFT4.Perturbative.Regge.Collinear
#print axioms AdS5CFT4.Perturbative.Regge.Collinear.actual_mellin
