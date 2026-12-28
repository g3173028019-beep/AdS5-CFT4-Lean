import AdS5CFT4.Gauge.VectorSourceRegularity
import AdS5CFT4.Gauge.VectorSourceBoundary

/-! # A pole of the actual boundary source-to-momentum response

The small-k normalizable Einstein mode is a nonremovable simple singularity
of the unit-source transfer in real Laplace frequency. Its finite residue is
strictly positive and tends to one in the natural dimensionless electric
normalization. The full complex quasinormal spectrum is not required. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open VectorShear Filter Set Real
open scoped Topology

def incident (l p : ℝ) := -hB l p/hA l p
def response (l p : ℝ) := incident l p*outA l p+outB l p
def residue (l p : ℝ) := -hB l p*outA l p/detL l p

theorem unit_source_solution {l p : ℝ} (g : inverseGood l p) (off : hA l p≠0) :
    Tendsto (totalS l p (incident l p) 1) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun x=>totalQ l p (incident l p) 1 x-jet l p x) (𝓝[>] 0) (𝓝 (response l p)) ∧
    ∀ x : ShearVolterra.Seg,0<(x:ℝ) →
      totalS l p (incident l p) 1 x=(x:ℝ)^3*(l*totalQ l p (incident l p) 1 x-
        (1-(x:ℝ)^4)*deriv (totalQ l p (incident l p) 1) x) ∧
      deriv (totalS l p (incident l p) 1) x= -(x:ℝ)^3*(l*deriv (totalQ l p (incident l p) 1) x+
        p*totalQ l p (incident l p) 1 x) := by
  have h : incident l p*hA l p+1*hB l p=0 := by unfold incident;field_simp;ring
  exact ⟨UV_source _ _ _ _,by simpa [response] using finite_part_charge l p (incident l p) 1,
    fun x hx=>sourced_equation g h x hx⟩

def star (p : ℝ) := if h : |p|<1/64 then rate p h else 0
private theorem star_norm (p : ℝ) : |star p|≤2*|p| := by
  unfold star;split_ifs with h
  · exact eig_bound p (branch_good p h)
  · rw [abs_zero]; positivity

theorem star_tends : Tendsto star (𝓝 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>abs_nonneg _) star_norm
  simpa using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.const_mul 2
private theorem on_branch : Tendsto (fun p : ℝ=>(star p,p)) (𝓝 0) (𝓝 ((0,0):Pars)) :=
  star_tends.prodMk_nhds tendsto_id

private theorem simple_limit {l p : ℝ} (good : inverseGood l p) (az : hA l p=0) (dn : detL l p≠0) :
    (∀ᶠ t : ℝ in 𝓝[≠] l,hA t p≠0) ∧
    Tendsto (fun t : ℝ=>(t-l)*response t p) (𝓝[≠] l) (𝓝 (residue l p)) := by
  have d := (det_deriv good).tendsto_slope
  have sr : Tendsto (fun t : ℝ=>hA t p/(t-l)) (𝓝[≠] l) (𝓝 (detL l p)) := by
    apply d.congr';filter_upwards with t; rw [slope_def_field,az,sub_zero]
  have coord : Tendsto (fun t : ℝ=>(t,p)) (𝓝[≠] l) (𝓝 ((l,p):Pars)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have bd := (detB_cont (l,p) good).tendsto.comp coord
  have aa := (out_cont (l,p) good).1.tendsto.comp coord
  have bb := (out_cont (l,p) good).2.tendsto.comp coord
  have reg : Tendsto (fun t : ℝ=>(t-l)*outB t p) (𝓝[≠] l) (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_id.mono_left nhdsWithin_le_nhds).sub
      (tendsto_const_nhds (x:=l))).mul bb
  have n := sr.eventually_ne dn
  refine ⟨?_,?_⟩
  · filter_upwards [n] with t ht;exact (div_ne_zero_iff.mp ht).1
  · have r := (((bd.neg.mul aa).div sr dn).add reg)
    simp only [add_zero] at r
    apply r.congr'
    filter_upwards with t
    unfold response incident
    change (-hB t p*outA t p)/(hA t p/(t-l))+(t-l)*outB t p=_
    rw [div_div_eq_mul_div];ring

/-- All sufficiently small real momenta (including arbitrarily small nonzero
physical k) exhibit a genuine source-to-response pole, without assuming its
residue, derivative, or normalizable overlap. -/
theorem actual_diffusion_pole : ∀ᶠ p : ℝ in 𝓝 0,
    0<residue (star p) p ∧ hA (star p) p=0 ∧
    (∀ᶠ t : ℝ in 𝓝[≠] (star p), inverseGood t p ∧ hA t p≠0) ∧
    Tendsto (fun t : ℝ=>(t-star p)*response t p) (𝓝[≠] (star p)) (𝓝 (residue (star p) p)) := by
  have gg := on_branch.eventually (good_near (0,0) good_zero)
  have d : 0<detL 0 0 := by rw [detL_origin];norm_num
  have b : hB 0 0<0 := by rw [detB_origin];norm_num
  have ds := on_branch.eventually (continuousAt_const.eventually_lt (detL_cont (0,0) good_zero) d)
  have bs := on_branch.eventually ((detB_cont (0,0) good_zero).eventually_lt continuousAt_const b)
  have sm : ∀ᶠ p : ℝ in 𝓝 0, |p|<1/64 := continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [gg,ds,bs,sm] with p hp hd hb hs
  change inverseGood (star p) p at hp
  change 0<detL (star p) p at hd
  change hB (star p) p<0 at hb
  have h : star p=rate p hs := dif_pos hs
  have e := eigen_match hs (h ▸ hp)
  rw [←h] at e
  have lin := simple_limit hp e.2.1 (ne_of_gt hd)
  have localG : ∀ᶠ t : ℝ in 𝓝[≠] (star p), inverseGood t p := by
    have cc : ContinuousAt (fun t : ℝ=>(t,p)) (star p) := continuousAt_id.prodMk continuousAt_const
    exact (cc.continuousWithinAt.tendsto).eventually (good_near _ hp)
  exact ⟨div_pos (mul_pos (neg_pos.mpr hb) (by linarith [e.2.2])) hd,e.2.1,localG.and lin.1,lin.2⟩

theorem residue_at_zero_momentum : Tendsto (fun p : ℝ=>residue (star p) p) (𝓝 0) (𝓝 1) := by
  have o : outA 0 0=1 := by simp [outA,ut,qReg]
  have c := (((detB_cont (0,0) good_zero).neg.mul (out_cont (0,0) good_zero).1).div
    (detL_cont (0,0) good_zero) (by rw [detL_origin];norm_num)).tendsto.comp on_branch
  simpa [Function.comp_def,residue,detB_origin,detL_origin,o] using c

#print axioms unit_source_solution
#print axioms actual_diffusion_pole
#print axioms residue_at_zero_momentum
end AdS5CFT4.Gauge.VectorSource
