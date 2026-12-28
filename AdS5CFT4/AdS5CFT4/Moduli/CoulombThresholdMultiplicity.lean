import AdS5CFT4.Moduli.CoulombThresholdCusp
import AdS5CFT4.Moduli.CoulombThresholdFock
import AdS5CFT4.Moduli.CoulombThresholdColor
import Mathlib.Data.Multiset.Filter
/-! Finite physical root multisets in the selected leading Gaussian
neutral scalar-pair spectral density. The massless Cartan continuum
can add any constant at positive invariant mass, which cancels from
the cusp. No extraction from the full interacting correlator assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Finset Set
open scoped Topology BigOperators
def spectrum{ι:Type*}[Fintype ι](mass:ι→ℝ)(c s:ℝ):ℝ:=
 c+∑r:ι,threshold (mass r) s
def spectralCusp{ι:Type*}[Fintype ι](mass:ι→ℝ)(c S h:ℝ):ℝ:=
 (spectrum mass c (S+h)-spectrum mass c S)/sqrt h
def multiplicity{ι:Type*}[Fintype ι](mass:ι→ℝ)(S:ℝ):ℕ:=
 (univ.filter fun r:ι=>4*(mass r)^2=S).card
lemma cusp_fin_sum{ι:Type*}(I:Finset ι)(mass:ι→ℝ){S:ℝ}(HS:0<S):
 Tendsto (fun h:ℝ=>∑r∈I,physicalCusp (mass r) S h) (𝓝[>]0)
   (𝓝 (∑r∈I,if 4*(mass r)^2=S then 1/(16*π^2*sqrt S) else 0)):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simp
 | @insert r I h IH=>
   simp only [sum_insert h]
   exact (actual_single_mass_cusp (mass r) HS).add IH
theorem actual_spectral_cusp{ι:Type*}[Fintype ι](mass:ι→ℝ)(c:ℝ){S:ℝ}(HS:0<S):
 Tendsto (spectralCusp mass c S) (𝓝[>]0) (𝓝 ((multiplicity mass S:ℝ)/(16*π^2*sqrt S))):=by
 classical
 have A:=cusp_fin_sum (univ:Finset ι) mass HS
 have E:(fun h:ℝ=>∑r:ι,physicalCusp (mass r) S h)=spectralCusp mass c S:=by
  funext h
  unfold physicalCusp spectralCusp spectrum
  rw [←sum_div,Finset.sum_sub_distrib]
  ring
 rw [E] at A
 unfold multiplicity
 have K:(∑r:ι,if 4*(mass r)^2=S then 1/(16*π^2*sqrt S) else 0)=
    ((univ.filter fun r=>4*(mass r)^2=S).card:ℝ)/(16*π^2*sqrt S):=by
  rw [←sum_filter]
  simp [nsmul_eq_mul]
  ring
 rw [K] at A
 exact A
theorem actual_threshold_multiplicity_unique{ι κ:Type*}[Fintype ι][Fintype κ]
 (m:ι→ℝ)(n:κ→ℝ)(c d:ℝ)
 (E:∀s>0,spectrum m c s=spectrum n d s){S:ℝ}(HS:0<S):
 multiplicity m S=multiplicity n S:=by
 have H:spectralCusp m c S=ᶠ[𝓝[>]0]spectralCusp n d S:=by
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h hh
  have hh:0<h:=hh
  unfold spectralCusp
  rw [E S HS,E (S+h) (add_pos HS hh)]
 have A:=actual_spectral_cusp m c HS
 have B:=actual_spectral_cusp n d HS
 have Q:=tendsto_nhds_unique (A.congr' H) B
 have D:16*π^2*sqrt S≠0:=by positivity
 field_simp [D] at Q
 exact_mod_cast Q
def massMultiplicity{ι:Type*}[Fintype ι](m:ι→ℝ)(M:ℝ):ℕ:=
 (univ.filter fun r:ι=>m r=M).card
lemma physical_multiplicity{ι:Type*}[Fintype ι](m:ι→ℝ)(H:∀i,0<m i){M:ℝ}(M0:0<M):
 multiplicity m (4*M^2)=massMultiplicity m M:=by
 unfold multiplicity massMultiplicity
 congr 1
 ext i
 simp only [mem_filter]
 constructor
 · intro E
   exact ⟨E.1,(sq_eq_sq₀ (H i).le M0.le).mp (by linarith only [E.2])⟩
 · intro E;exact ⟨E.1,by rw [E.2]⟩
lemma nonpositive_mass_count{ι:Type*}[Fintype ι](m:ι→ℝ)(hm:∀i,0<m i){M:ℝ}(M0:¬0<M):
 massMultiplicity m M=0:=by
 unfold massMultiplicity
 rw [show (univ.filter fun i=>m i=M)=∅ by
  ext i
  simp [show m i≠M from fun e=>M0 (e ▸ hm i)]]
 simp
theorem recover_mass_multiplicity{ι κ:Type*}[Fintype ι][Fintype κ]
 (m:ι→ℝ)(n:κ→ℝ)(hm:∀i,0<m i)(hn:∀j,0<n j)(c d:ℝ)
 (E:∀s>0,spectrum m c s=spectrum n d s)(M:ℝ):
 massMultiplicity m M=massMultiplicity n M:=by
 by_cases M0:0<M
 · rw [←physical_multiplicity m hm M0,←physical_multiplicity n hn M0]
   exact actual_threshold_multiplicity_unique m n c d E (by positivity)
 · rw [nonpositive_mass_count m hm M0,nonpositive_mass_count n hn M0]
def massMultiset{ι:Type*}[Fintype ι](m:ι→ℝ):Multiset ℝ:=(univ:Finset ι).val.map m
lemma multiset_counts{ι:Type*}[Fintype ι](m:ι→ℝ)(M:ℝ):
 (massMultiset m).count M=massMultiplicity m M:=by
 unfold massMultiset massMultiplicity
 rw [Multiset.count_map]
 change (Multiset.filter (fun i:ι=>M=m i) (univ:Finset ι).val).card=
   (Multiset.filter (fun i:ι=>m i=M) (univ:Finset ι).val).card
 congr 1
 exact Multiset.filter_congr (fun _ _=>eq_comm)
theorem recover_mass_multiset{ι κ:Type*}[Fintype ι][Fintype κ]
 (m:ι→ℝ)(n:κ→ℝ)(hm:∀i,0<m i)(hn:∀j,0<n j)(c d:ℝ)
 (E:∀s>0,spectrum m c s=spectrum n d s):massMultiset m=massMultiset n:=by
 apply Multiset.ext.mpr
 intro M
 rw [multiset_counts,multiset_counts,recover_mass_multiplicity m n hm hn c d E]
#print axioms actual_spectral_cusp
#print axioms recover_mass_multiset
end AdS5CFT4.Moduli.CoulombThreshold
