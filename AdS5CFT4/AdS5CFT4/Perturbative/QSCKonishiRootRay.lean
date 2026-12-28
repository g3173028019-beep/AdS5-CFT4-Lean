import AdS5CFT4.Perturbative.QSCKonishiRootQAnalytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Basic

/-! Physical imaginary-ray uniqueness in the actual
Zhukovsky variable. The arc of cut roots accumulates
at x=i, a point inside the analytic domain of the same
mixed-Q projection. A cut-identically-zero Q_i must
therefore vanish on the entire vertical exterior ray. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Real Set Filter
open AdS5CFT4.Perturbative.QSC.ShortCut
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def exteriorRay:Set ℂ:=(fun y:ℝ=>(y:ℂ)*I) '' Ici (1:ℝ)

theorem exteriorRay_connected:IsPreconnected exteriorRay:=by
  exact isPreconnected_Ici.image _ (by fun_prop)

theorem I_mem_exteriorRay:I∈exteriorRay:=⟨1,mem_Ici.mpr le_rfl,by simp⟩

theorem exteriorRay_domain(g:ℝ)(G:0<g):exteriorRay⊆rootDomain g:=by
  rintro x ⟨y,Y,rfl⟩
  have Y0:1≤y:=Y
  have X0:(y:ℂ)*I≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) I_ne_zero
  refine ⟨X0,?_⟩
  rw [Complex.add_im,exterior_im_formula]
  have A:1≤Complex.normSq ((y:ℂ)*I):=by
    rw [Complex.normSq_eq_norm_sq,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    nlinarith
  have B:0≤1-(Complex.normSq ((y:ℂ)*I))⁻¹:=sub_nonneg.mpr (inv_le_one_of_one_le₀ A)
  have C:0≤g*((y:ℂ)*I).im*(1-(Complex.normSq ((y:ℂ)*I))⁻¹):=by
    simp only [Complex.mul_im,Complex.ofReal_re,I_im,mul_one,Complex.ofReal_im,I_re,mul_zero,add_zero]
    positivity
  rw [show (I/2:ℂ).im=1/2 by norm_num]
  exact add_pos_of_nonneg_of_pos C (by norm_num)

theorem exterior_re_formula(g:ℝ)(z:ℂ):
    (rapidity g z).re=g*z.re*(1+(Complex.normSq z)⁻¹):=by
  unfold rapidity
  simp [Complex.mul_re,Complex.add_re,Complex.inv_re,div_eq_mul_inv]
  ring

theorem actual_imaginary_exterior_ray(g:ℝ)(G:0<g)(u:ℂ)(U:0<u.im)(R:u.re=0):
    exterior g u∈exteriorRay:=by
  let x:=exterior g u
  have S:=upper_slit g u U
  have X:=exterior_spec g u G S
  have H:0<x.im:=exterior_im_sign g G S U
  have A:x.re=0:=by
    have J:=congrArg Complex.re X.2
    rw [R,exterior_re_formula] at J
    have L:0≤(Complex.normSq x)⁻¹:=inv_nonneg.mpr (normSq_nonneg x)
    have K:0<1+(Complex.normSq x)⁻¹:=by linarith
    exact (mul_eq_zero.mp J).resolve_right K.ne' |> fun V=>(mul_eq_zero.mp V).resolve_left G.ne'
  have E:x=(x.im:ℂ)*I:=by
    apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im,A]
  have B:‖x‖=x.im:=by
    calc
      ‖x‖=‖(x.im:ℂ)*I‖:=congrArg norm E
      _=x.im:=by rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos H]
  exact ⟨x.im,mem_Ici.mpr (by rw [←B];exact X.1.le),E.symm⟩

/-- Positive real rapidities tending to zero give a
punctured-limit sequence of original cut roots. -/
theorem root_arc_frequent(g:ℝ)(G:0<g)(f:ℂ→ℂ)
    (H:∀t:ℝ,|t|<2*g→f (upperRoot g t)=0):
    ∃ᶠ x in 𝓝[≠] I,f x=0:=by
  let t:=fun n:ℕ=>g/(1+(n:ℝ))
  have L:Tendsto t atTop (𝓝 0):=by
    have T:=tendsto_inv_atTop_zero (𝕜:=ℝ)
    have A:Tendsto (fun n:ℕ=>1+(n:ℝ)) atTop atTop:=
      tendsto_atTop_add_const_left atTop 1 (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [t,div_eq_mul_inv,Function.comp_def] using (T.comp A).const_mul g
  have P(n:ℕ):0<t n:=by unfold t;positivity
  have Q(n:ℕ):|t n|<2*g:=by
    rw [abs_of_pos (P n)]
    have X:t n≤g:=by unfold t;exact div_le_self G.le (by linarith [show 0≤(n:ℝ) by positivity])
    linarith
  have C:= (upperRoot_continuous_all g).continuousAt.tendsto.comp L
  rw [upperRoot_at_zero] at C
  have N:Tendsto (fun n:ℕ=>upperRoot g (t n)) atTop (𝓝[≠] I):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨C,Eventually.of_forall (fun n=>?_ )⟩
    intro H
    have J:=congrArg Complex.re H
    change t n/(2*g)=0 at J
    exact (div_pos (P n) (by positivity)).ne' J
  exact N.frequently (Eventually.of_forall (fun n=>H (t n) (Q n))).frequently

theorem raw_cutQ_zero_imaginary(g d:ℝ)(c:Fin 4→Polynomial ℂ)(q:ℂ→Mat4)
    (D:∀u,0<u.im→MatrixDiffAt q u)(G:0<g)(i:Fin 4)
    (H:∀t:ℝ,|t|<2*g→cutQRaw g d c q false t i=0):
    ∀u:ℂ,0<u.im→u.re=0→trialQRaw g d c q u i=0:=by
  have A:AnalyticOnNhd ℂ (fun x=>rootQRaw g d c q x i) exteriorRay:=
    fun x X=>raw_rootQ_analytic g d c q D x (exteriorRay_domain g G X) i
  have J:∀t:ℝ,|t|<2*g→ rootQRaw g d c q (upperRoot g t) i=0:=by
    intro t T
    rw [raw_rootQ_upperBank g d c q G t T]
    exact H t T
  have B:=A.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const exteriorRay_connected I_mem_exteriorRay
    (root_arc_frequent g G _ J)
  intro u U R
  have E:=B (actual_imaginary_exterior_ray g G u U R)
  rw [show (fun x=>rootQRaw g d c q x i) (exterior g u)=trialQRaw g d c q u i from
    congrFun (raw_rootQ_exterior g d c q G u U) i] at E
  exact E

#print axioms actual_imaginary_exterior_ray
#print axioms raw_cutQ_zero_imaginary
end AdS5CFT4.Perturbative.QSC.MixedQ
