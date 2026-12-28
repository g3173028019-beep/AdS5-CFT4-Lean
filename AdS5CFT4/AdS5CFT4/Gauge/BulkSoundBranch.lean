import AdS5CFT4.Gauge.BulkSoundEvans
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! # Existence, attenuation and local uniqueness of both gravitational sound modes

Parameterizing by c=w/q resolves the acoustic double zero. Dividing the
actual Evans moment by its NONZERO factor -12(c+c₀)H₁ makes its c derivative
exactly the identity. The implicit function theorem now applies to the full
Banach-space radial solution, not its formal gradient truncation. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Filter Set
open scoped Topology ContDiff

def corr (b : ℂ) (z : Params) :=
  -(4*I*z.2*(alpha z.2-2)*h1 z.2 z.1+h2 z.2 z.1+z.1*h3 z.2 z.1)/
    (12*(z.2+b)*h1 z.2 z.1)
def dispersion (b : ℂ) (z : Params) := z.2-b+z.1*corr b z

theorem center_corr {b : ℂ} (hb : b^2=1/3) : corr b (0,b)=I/3 := by
  have ne : b≠0 := by intro e;rw [e] at hb;norm_num at hb
  unfold corr;dsimp;rw [center_moment hb,(center_actual hb).2.2.2,center hb];field_simp [ne];ring
private theorem fact {b : ℂ} (hb : b^2=1/3) {z : Params} (denom : 12*(z.2+b)*h1 z.2 z.1≠0) :
    evans z.2 z.1= -(12*(z.2+b)*h1 z.2 z.1)*dispersion b z := by
  let D:=12*(z.2+b)*h1 z.2 z.1
  let V:=4*I*z.2*(alpha z.2-2)*h1 z.2 z.1+h2 z.2 z.1+z.1*h3 z.2 z.1
  have E : D*corr b z= -V := by change D*(-V/D)=_;rw [mul_comm];exact div_mul_cancel₀ _ denom
  calc evans z.2 z.1 = -D*(z.2-b)+z.1*V := by
         rw [evans_split];unfold D V lead alpha;linear_combination -(12*h1 z.2 z.1)*hb
       _ = -D*dispersion b z := by unfold dispersion;linear_combination z.1*E
private theorem base_den {b : ℂ} (hb : b^2=1/3) : 12*(b+b)*h1 b 0≠0 := by
  rw [center_moment hb];have n : b≠0 := by intro e;rw [e] at hb;norm_num at hb
  rw [←two_mul];exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) n)) (by norm_num)
private def tangent : Params→L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ+(I/3:ℂ)•ContinuousLinearMap.fst ℂ ℂ ℂ

theorem sound_branch {b : ℂ} (hb : b^2=1/3) :
    ∃ c : ℂ→ℂ,c 0=b ∧ HasDerivAt c (-I/3) 0 ∧
      (∀ᶠ q in 𝓝 (0:ℂ),good (c q) q ∧ evans (c q) q=0 ∧ profile (c q) q VectorShear.zero≠0) ∧
      (∀ᶠ z : Params in 𝓝 (0,b),evans z.2 z.1=0 ↔ c z.1=z.2) := by
  have h := sound_good hb
  obtain ⟨_,cy,a,v,w⟩:=actual_regular (z:=(0,b)) h
  unfold sm at a v w cy
  have A : ContDiffAt ℂ ω (fun z : Params=>12*(z.2+b)*h1 z.2 z.1) (0,b) := by fun_prop
  have C : ContDiffAt ℂ ω (corr b) (0,b) := by unfold corr alpha;apply ContDiffAt.div <;> first | assumption | exact base_den hb | fun_prop
  have ds := C.hasStrictFDerivAt (C.differentiableAt (by simp)).hasFDerivAt (by simp)
  have F : HasStrictFDerivAt (dispersion b) tangent (0,b) := by
    have m:=(hasStrictFDerivAt_fst (𝕜:=ℂ) (p:=((0,b):Params))).mul ds
    have s:=(hasStrictFDerivAt_snd (𝕜:=ℂ) (p:=((0,b):Params))).sub_const b
    change HasStrictFDerivAt _ _ _;convert s.add m using 1 <;> try rfl
    rw [center_corr hb];apply ContinuousLinearMap.ext;intro t
    change t.2+I/3*t.1=t.2+((0:ℂ)*_+I/3*t.1);ring
  let r := ContinuousLinearMap.inr ℂ ℂ ℂ
  have ir : tangent.comp r=ContinuousLinearMap.id ℂ ℂ := by apply ContinuousLinearMap.ext;intro t;change (t+(I/3)*0)=t;simp
  have inv : (tangent.comp r).IsInvertible := by rw [ir];exact ⟨ContinuousLinearEquiv.refl ℂ ℂ,rfl⟩
  let c:=F.implicitFunctionOfProdDomain inv
  have t : Tendsto c (𝓝 0) (𝓝 b):=F.tendsto_implicitFunctionOfProdDomain inv
  have E:=F.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have cz : c 0=b:=E.self_of_nhds.mp rfl
  have dv:=F.hasStrictFDerivAt_implicitFunctionOfProdDomain inv
  change HasStrictFDerivAt c (-(tangent.comp r).inverse ∘L (tangent.comp (ContinuousLinearMap.inl ℂ ℂ ℂ))) 0 at dv
  rw [ir,ContinuousLinearMap.inverse_id] at dv
  have d : HasDerivAt c (-I/3) 0 := by
    apply dv.hasFDerivAt.hasDerivAt.congr_deriv;change -((0:ℂ)+I/3*1)=_;ring
  have n:=A.continuousAt.eventually_ne (base_den hb)
  have z : dispersion b (0,b)=0 := by simp [dispersion]
  have bi : ∀ᶠ x : Params in 𝓝 (0,b),evans x.2 x.1=0 ↔ c x.1=x.2 := by
    filter_upwards [E,n] with x e ne;rw [fact hb ne,mul_eq_zero,or_iff_right (neg_ne_zero.mpr ne),←z];exact e
  have pu : ContinuousAt (fun z : Params=>profile z.2 z.1 VectorShear.zero) (0,b) :=
    (ContinuousMap.evalCLM ℂ VectorShear.zero).continuous.continuousAt.comp cy.continuousAt
  have nz : profile b 0 VectorShear.zero≠0 := by rw [(center_actual hb).2.1];exact one_ne_zero
  have pt : Tendsto (fun u : ℂ=>(u,c u)) (𝓝 0) (𝓝 (0,b)) := tendsto_id.prodMk_nhds t
  refine ⟨c,cz,d,?_,bi⟩
  filter_upwards [pt.eventually (good_near (z:=(0,b)) h),pt.eventually bi,pt.eventually (pu.eventually_ne nz)] with q g e non
  exact ⟨g,e.mpr rfl,non⟩

#print axioms sound_branch
end AdS5CFT4.Gauge.BulkSound
