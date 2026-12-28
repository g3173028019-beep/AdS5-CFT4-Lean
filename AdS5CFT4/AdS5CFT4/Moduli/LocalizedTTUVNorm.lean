import AdS5CFT4.Moduli.LocalizedTTUVIndicial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Actual positive Euclidean mixed-tensor radial norm (angular and
Euclidean time factors are positive constants). Its radial density is
r³(A²+B²+3C²) because the metric determinant factor f/f cancels.
Under the controlled power asymptotics of the preceding result,
the growing and decaying indicial branches have genuinely different
integrable tails. No existence of either global branch is claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Filter Set Real MeasureTheory Localized Localized.Ix
open scoped Topology BigOperators

def radialNorm(A B C:ℝ→ℝ)(u:ℝ):ℝ:=
  u^3*(A u^2+B u^2+3*C u^2)
theorem trace_square_norm(A B C:ℝ):
    sumIx (fun i=>sumIx (fun j=>mixedTensor A B C i j*mixedTensor A B C j i))=
      A^2+B^2+3*C^2:=by
  simp [sumIx,mixedTensor,component,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  ring

/-- An actual positive finite coefficient in a power asymptotic
determines existence of an integrable right tail. -/
theorem positive_power_tail {d c:ℝ}{f:ℝ→ℝ}(cp:0<c)(meas:Measurable f)
    (lim:Tendsto (fun u=>f u/u^d) atTop (𝓝 c)):
    (∃R>0,IntegrableOn f (Ioi R))↔d< -1:=by
  have E:∀ᶠ u in atTop, c/2<f u/u^d∧f u/u^d<2*c:=
    (lim.eventually_const_lt (by linarith)).and (lim.eventually_lt_const (by linarith))
  obtain ⟨R₀,r0⟩:=eventually_atTop.mp E
  let R:=max 1 R₀
  have rp:0<R:=zero_lt_one.trans_le (le_max_left _ _)
  have bounds(u:ℝ)(hu:R<u):c/2*u^d≤f u∧f u≤2*c*u^d:=by
    have e:=r0 u ((le_max_right 1 R₀).trans hu.le)
    have up:=rp.trans hu
    exact ⟨(lt_div_iff₀ (rpow_pos_of_pos up d)).mp e.1 |>.le,
      (div_lt_iff₀ (rpow_pos_of_pos up d)).mp e.2 |>.le⟩
  constructor
  · rintro ⟨r,rp',int⟩
    let s:=max r R
    have sp:0<s:=rp.trans_le (le_max_right _ _)
    have ii:IntegrableOn f (Ioi s):=int.mono_set (Ioi_subset_Ioi (le_max_left _ _))
    have jj:IntegrableOn (fun u:ℝ=>(c/2)*u^d) (Ioi s):=by
      apply ii.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have uu:0<u:=sp.trans hu
      rw [Real.norm_eq_abs,abs_of_pos (mul_pos (by positivity) (rpow_pos_of_pos uu d))]
      exact (bounds u ((le_max_right r R).trans_lt hu)).1
    have j:=jj.const_mul (2/c)
    have eq:(fun u:ℝ=>2/c*((c/2)*u^d))=(fun u:ℝ=>u^d):=by
      funext u;field_simp [cp.ne']
    rw [eq] at j
    exact (integrableOn_Ioi_rpow_iff sp).mp j
  · intro dd
    refine ⟨R,rp,?_⟩
    apply ((integrableOn_Ioi_rpow_of_lt dd rp).const_mul (2*c)).mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have e:=bounds u hu
    have fpos:0≤f u:=(mul_nonneg (by positivity) (rpow_nonneg (rp.trans hu).le d)).trans e.1
    rw [Real.norm_eq_abs,abs_of_nonneg fpos]
    exact e.2

theorem actual_norm_asymptotic {p a b:ℝ}{A B C:ℝ→ℝ}
    (Arate:Tendsto (fun u=>A u/u^(p+2)) atTop (𝓝 a))
    (Brate:Tendsto (fun u=>B u/u^p) atTop (𝓝 b))
    (tr:∀ᶠ u in atTop,A u+B u+3*C u=0):
    Tendsto (fun u=>radialNorm A B C u/u^(2*p+7)) atTop (𝓝 (4/3*a^2)):=by
  have iz:Tendsto (fun u:ℝ=>(u⁻¹)^2) atTop (𝓝 0):=by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have b0:Tendsto (fun u=>B u/u^(p+2)) atTop (𝓝 0):=by
    have h:=Brate.mul iz
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [rpow_add hu,rpow_two]
    field_simp [hu.ne',(rpow_pos_of_pos hu p).ne']
  have c0:Tendsto (fun u=>C u/u^(p+2)) atTop (𝓝 (-a/3)):=by
    have h:=((Arate.add b0).neg.div_const 3)
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [tr,eventually_gt_atTop (0:ℝ)] with u q hu
    have e:C u= -(A u+B u)/3:=by linarith
    rw [e];ring
  have l:=((Arate.pow 2).add (b0.pow 2)).add ((c0.pow 2).const_mul 3)
  have eq:a^2+0^2+3*(-a/3)^2=4/3*a^2:=by ring
  rw [eq] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have e:u^(2*p+7)=u^3*(u^(p+2))^2:=by
    rw [←rpow_natCast (x:=u) (n:=3),←rpow_natCast (x:=u^(p+2)) (n:=2),
      ←rpow_mul hu.le,←rpow_add hu]
    congr 1;push_cast;ring
  rw [radialNorm,e]
  field_simp [hu.ne',(rpow_pos_of_pos hu (p+2)).ne']
  <;>ring
theorem source_vs_decay_norm {L H b p:ℝ}(lp:0<L)(hp:0<H)(bn:b≠0)
    {A B C Bp Bpp:ℝ→ℝ}
    (measA:Measurable A)(measB:Measurable B)(measC:Measurable C)
    (rate:Tendsto (fun u=>B u/u^p) atTop (𝓝 b))
    (rateD:Tendsto (fun u=>u*Bp u/u^p) atTop (𝓝 (b*p)))
    (rateDD:Tendsto (fun u=>u^2*Bpp u/u^p) atTop (𝓝 (b*p*(p-1))))
    (row:∀u>H,polynomializedMaster (physicalBg L H u) (massSquared1 L) (B u) (Bp u) (Bpp u)=0∧
      HasDerivAt B (Bp u) u∧HasDerivAt Bp (Bpp u) u)
    (equation:∀u>H,masterD (physicalBg L H u)*A u=
      eliminationNumer (physicalBg L H u).f (physicalBg L H u).fp u (B u) (Bp u))
    (tr:∀ᶠ u in atTop,A u+B u+3*C u=0):
    (∃R>0,IntegrableOn (radialNorm A B C) (Ioi R))↔p= -7:=by
  have ar:=reconstructed_time_power lp hp rate rateD equation
  have k:=necessary_UV_power lp hp bn rate rateD rateDD row
  have cpos:0<4/3*(-(p+5)*b/L^2)^2:=by
    rcases k with e|e <;>rw [e] <;>positivity [sq_pos_of_ne_zero bn]
  have m:Measurable (radialNorm A B C):=by unfold radialNorm;fun_prop
  rw [positive_power_tail cpos m (actual_norm_asymptotic ar rate tr)]
  rcases k with e|e <;>rw [e] <;>norm_num
#print axioms trace_square_norm
#print axioms source_vs_decay_norm
end AdS5CFT4.Moduli.Localized.GL
