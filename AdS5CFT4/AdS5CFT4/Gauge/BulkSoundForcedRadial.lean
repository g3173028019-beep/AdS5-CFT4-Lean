import AdS5CFT4.Gauge.BulkSoundUnitSource
import AdS5CFT4.Gauge.BulkSoundOnShell

/-! # Actual inhomogeneous source solution, not just a formal Evans quotient
For general horizon amplitude H and prescribed Dirichlet source j, solve the
regular projected problem. H⋅Ev+j⋅EvSource=0 is precisely the remaining radial
constraint. In particular j=1 is realized away from the pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Set Filter MeasureTheory
open ShearVolterra (Seg)
open scoped Topology
def totalD (c q H j : ℂ) : S := H•solveD c q+j•sourceSlope c q
def totalY (c q H j : ℂ) : S := H•profile c q+j•sourceY c q
def totalR (c q H j : ℂ) : S := H•drive c q+j•sourceDrive c q
def hall (H : ℂ) (D : S) (t : ℝ) := H-∫v in t..1,extn D v
def totalFlux (R : S) (t : ℝ) := -(∫v in 0..t,(v:ℂ)^2*extn R v)

theorem hval (c q H j : ℂ) (u : Seg) : hall H (totalD c q H j) u=totalY c q H j u := by
  unfold hall;rw [←neg_eq_iff_eq_neg.mpr (primitive_exact (totalD c q H j) u)]
  change H-(-primitive (totalD c q H j) u)=_
  simp [totalD,totalY,profile,sourceY,map_add,map_smul];ring

theorem total_fixed {c q : ℂ} (ok : good c q) (H j : ℂ) : totalD c q H j=project c (totalR c q H j) := by
  rw [totalD,totalR,map_add,map_smul,map_smul,←radial_fixed ok,←source_fixed ok]
theorem total_condition (c q H j : ℂ) : moment (totalR c q H j)=H*evans c q+j*sourceMoment c q := by
  simp [totalR,evans,sourceMoment]
theorem total_splitting (c q H j : ℂ) : totalR c q H j = bFun c q*totalD c q H j+vFun c q*totalY c q H j+j•srcF c q := by
  ext u;simp [totalR,totalD,totalY,drive,sourceDrive];ring

theorem hall_d (H : ℂ) (D : S) (t : ℝ) : HasDerivAt (hall H D) (extn D t) t := by
  have a:=ext_cont D
  have d:=intervalIntegral.integral_hasDerivAt_left (a:=t) (b:=1) (a.intervalIntegrable t 1)
    (a.stronglyMeasurableAtFilter ..) a.continuousAt
  apply ((hasDerivAt_const t H).fun_sub d).congr_deriv;simp

/-- Universal derivative identity for any projected physical forcing with
zero compatibility moment, including logarithmic UV sources. -/
theorem projected_D {c : ℂ} (hg : IsUnit (den c)) {D R : S} (fixed : D=project c R)
    (balance : moment R=0) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    ∃v:ℂ,HasDerivAt (extn D) v t ∧
      coefA c t*v+coefAd c t*extn D t= -((t:ℂ)^2*extn R t) := by
  have phys (u : Seg) : coefA c u*D u=totalFlux R u := by
    have e:=congrArg (fun W : S=>W u) fixed
    change D u= -(den c u^2*green R u) at e
    have k:=green_exact R u;rw [balance,mul_zero,sub_zero] at k
    rw [e,den_val];unfold totalFlux coefA;rw [←k];field_simp [g_nz hg u]
  let u : Seg:=⟨t,ht.1.le,ht.2.le⟩
  have gn : g c t≠0:=g_nz hg u
  have ha : coefA c t≠0 := by
    unfold coefA;apply div_ne_zero;apply mul_ne_zero;exact pow_ne_zero _ (ofReal_ne_zero.mpr ht.1.ne')
    · unfold f;exact_mod_cast (show 1-t^2≠0 by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith [ht.1])])
    · exact pow_ne_zero _ gn
  have eq : (fun s : ℝ=>coefA c s*extn D s)=ᶠ[𝓝 t]totalFlux R := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    let x : Seg:=⟨s,hs.1.le,hs.2.le⟩
    simpa only [←ext_val D x] using phys x
  have ed : extn D=ᶠ[𝓝 t] fun v=>totalFlux R v/coefA c v := by
    filter_upwards [eq,(ad gn).continuousAt.eventually_ne ha] with s e ne;exact (eq_div_iff ne).mpr (by rw [mul_comm];exact e)
  have a := (Complex.continuous_ofReal.pow 2).mul (ext_cont R)
  have F:HasDerivAt (totalFlux R) (-((t:ℂ)^2*extn R t)) t :=
    (intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=t) (a.intervalIntegrable 0 t) (a.stronglyMeasurableAtFilter ..) a.continuousAt).neg
  have d:=((F.div (ad gn) ha).congr_of_eventuallyEq ed)
  refine ⟨_,d,?_⟩;have P:=((ad gn).mul d).congr_of_eventuallyEq eq.symm |>.unique F
  rw [add_comm] at P;exact P

theorem source_balance (c q : ℂ) (ne : evans c q≠0) :
    moment (totalR c q (-(sourceMoment c q)/evans c q) 1)=0 := by
  rw [total_condition];field_simp [ne];ring

#print axioms projected_D
#print axioms source_balance
end AdS5CFT4.Gauge.BulkSound
