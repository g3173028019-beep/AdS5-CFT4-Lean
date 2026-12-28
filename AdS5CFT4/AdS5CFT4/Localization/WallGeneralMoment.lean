import AdS5CFT4.Localization.WallGeneralJet
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Every actual real-source derivative of the arbitrary Weyl
generating packet passes through the original Gaussian Fourier
integral by the true Cauchy/Gaussian L¹ domination. This yields
all angular jets, with no restriction to the radial or cubic tower. -/
noncomputable section
open Real Complex Finset MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
namespace AdS5CFT4.Localization.WallGeneralSource
open WallCartan WallGaussianPair

def moment{n:ℕ}(s:ℂ)(k:ℕ)(m v:C n)(t:ℝ):ℂ:=
  ∫x:C n,chi x m*angleJet s k (t:ℂ) v x

theorem integrand_cont{n:ℕ}(s:ℂ)(k:ℕ)(t:ℝ)(m v:C n):
    Continuous (fun x:C n↦chi x m*angleJet s k (t:ℂ) v x):=
  (chi_cont m).mul (angleJet_cont s k (t:ℂ) v)

theorem integrand_bound{n:ℕ}{s:ℂ}(S0:0<s.re)(k:ℕ){t:ℝ}(T:|t|<1)(m v x:C n):
    ‖chi x m*angleJet s k (t:ℂ) v x‖≤jetEnv s k v x:=by
  rw [norm_mul,chi_norm,one_mul]
  apply angleJet_bound S0 k _ v x
  simpa [Complex.norm_real,Real.norm_eq_abs] using T.le

theorem moment_integrable{n:ℕ}{s:ℂ}(S0:0<s.re)(k:ℕ){t:ℝ}(T:|t|<1)(m v:C n):
    Integrable (fun x:C n↦chi x m*angleJet s k (t:ℂ) v x):=
  (jetEnv_integrable S0 k v).mono' (integrand_cont s k t m v).aestronglyMeasurable
    (Eventually.of_forall (integrand_bound S0 k T m v))

theorem moment_deriv{n:ℕ}{s:ℂ}(S0:0<s.re)(k:ℕ){t:ℝ}(T:|t|<1)(m v:C n):
    HasDerivAt (moment s k m v) (moment s (k+1) m v t) t:=by
  unfold moment
  have J(s':ℝ)(x:C n):HasDerivAt (fun z:ℝ↦chi x m*angleJet s k (z:ℂ) v x)
      (chi x m*angleJet s (k+1) (s':ℂ) v x) s' :=
    ((angleJet_deriv s k (s':ℂ) v x).comp_ofReal).const_mul _
  have T':t∈Ioo (-1:ℝ) 1:=abs_lt.mp T
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun (z:ℝ) (x:C n)↦chi x m*angleJet s k (z:ℂ) v x)
    (F':=fun (z:ℝ) (x:C n)↦chi x m*angleJet s (k+1) (z:ℂ) v x)
    (Ioo_mem_nhds T'.1 T'.2)
    (Eventually.of_forall (fun z↦(integrand_cont s k z m v).aestronglyMeasurable))
    (moment_integrable S0 k T m v)
    (integrand_cont s (k+1) t m v).aestronglyMeasurable
    (Eventually.of_forall (fun x z Z↦integrand_bound S0 (k+1) (abs_lt.mpr Z) m v x))
    (jetEnv_integrable S0 (k+1) v)
    (Eventually.of_forall (fun x z _↦J z x))).2

theorem divided_moments{n:ℕ}{s:ℂ}(S0:0<s.re)(k:ℕ){t:ℝ}(T:|t|<1)(m v:C n):
    iteratedDeriv k (moment s 0 m v) t=moment s k m v t:=by
  induction k generalizing t with
  | zero=>rfl
  | succ k IH=>
    rw [iteratedDeriv_succ]
    have A:t∈Ioo (-1:ℝ) 1:=abs_lt.mp T
    have E:iteratedDeriv k (moment s 0 m v)=ᶠ[𝓝 t] moment s k m v:=by
      filter_upwards [Ioo_mem_nhds A.1 A.2] with y Y
      exact IH (abs_lt.mpr Y)
    rw [E.deriv_eq]
    exact (moment_deriv S0 k T m v).deriv

def outJet{n:ℕ}(s:ℂ)(k:ℕ)(m v:C n)(t:ℝ):ℂ:=
  z n s*(Complex.I/s)^k*angleJet s⁻¹ k ((Complex.I/s)*(t:ℂ)) v m

theorem outJet_deriv{n:ℕ}(s:ℂ)(k:ℕ)(m v:C n)(t:ℝ):
    HasDerivAt (outJet s k m v) (outJet s (k+1) m v t) t:=by
  let b:ℂ:=Complex.I/s
  have Hb:HasDerivAt (fun z:ℂ↦b*z) b (t:ℂ):=by simpa using (hasDerivAt_id' (t:ℂ)).const_mul b
  have D:HasDerivAt (fun z:ℂ↦angleJet s⁻¹ k (b*z) v m)
      (angleJet s⁻¹ (k+1) (b*(t:ℂ)) v m*b) (t:ℂ):=
    by simpa only [Function.comp_def] using (angleJet_deriv s⁻¹ k (b*(t:ℂ)) v m).comp _ Hb
  have E:=D.comp_ofReal.const_mul (z n s*b^k)
  have J:outJet s (k+1) m v t=z n s*b^k*(angleJet s⁻¹ (k+1) (b*(t:ℂ)) v m*b):=by
    unfold outJet
    rw [pow_succ]
    unfold b
    ring
  rw [J]
  exact E

theorem out_iterated{n:ℕ}(s:ℂ)(k:ℕ)(m v:C n):
    iteratedDeriv k (outJet s 0 m v)=outJet s k m v:=by
  induction k with
  | zero=>rfl
  | succ k IH=>rw [iteratedDeriv_succ,IH];funext t;exact (outJet_deriv s k m v t).deriv

theorem moment_zero{n:ℕ}{s:ℂ}(S0:0<s.re)(m v:C n):
    moment s 0 m v=outJet s 0 m v:=by
  funext t
  unfold moment outJet
  simp_rw [angleJet_zero]
  rw [actual_fourier S0]
  rw [pow_zero,mul_one]
  congr 2
  ring

theorem all_angular_fourier{n:ℕ}{s:ℂ}(S0:0<s.re)(k:ℕ)(m v:C n):
    (∫x:C n,chi x m*angleJet s k 0 v x)=z n s*(Complex.I/s)^k*angleJet s⁻¹ k 0 v m:=by
  have E:=divided_moments S0 k (t:=0) (by norm_num) m v
  rw [moment_zero S0,out_iterated] at E
  unfold moment outJet at E
  simpa only [Complex.ofReal_zero,mul_zero] using E.symm
#print axioms moment_deriv
#print axioms all_angular_fourier
end AdS5CFT4.Localization.WallGeneralSource
