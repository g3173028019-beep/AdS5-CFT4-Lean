import AdS5CFT4.Perturbative.MirrorPolePartialReadout
/-! The polynomial partial fractions give the actual local principal
part at each measured pole. Other terms are genuinely continuous on
a neighborhood of the pole, so the simple coefficient has the true
punctured-neighborhood interpretation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorPolePeriod
open Polynomial Filter Complex Finset Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def regularPart(s:Finset ℂ)(n:ℂ→ℕ)(c:(p:ℂ)→Fin (n p)→ℂ)(p z:ℂ):ℂ:=
  ∑q∈s.erase p,∑j:Fin (n q),c q j/(z-q)^(n q-j.val)

theorem regularPart_cont(s:Finset ℂ)(n:ℂ→ℕ)(c:(p:ℂ)→Fin (n p)→ℂ)(p:ℂ):
    ContinuousAt (regularPart s n c p) p:=by
  unfold regularPart
  have T {ι:Type}[DecidableEq ι](u:Finset ι)(h:ι→ℂ→ℂ)
      (H:∀i∈u,ContinuousAt (h i) p):ContinuousAt (fun z=>∑i∈u,h i z) p:=by
    induction u using Finset.induction_on with
    | empty=>simp only [sum_empty];exact continuousAt_const
    | @insert i u M ih=>
      simp only [sum_insert M]
      exact (H i (mem_insert_self _ _)).add (ih (fun j J=>H j (mem_insert_of_mem J)))
  apply T
  intro q Q
  apply T
  intro j _
  exact continuousAt_const.div (((continuousAt_id.sub continuousAt_const).pow _))
    (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_erase Q).symm))

theorem all_near_away(s:Finset ℂ){p:ℂ}:
    ∀ᶠ z:ℂ in 𝓝[≠] p,∀q∈s,z≠q:=by
  apply (eventually_all_finset s).mpr
  intro q Q
  by_cases E:q=p
  · subst q
    exact self_mem_nhdsWithin
  · exact (continuousAt_id.eventually_ne (Ne.symm E)).filter_mono nhdsWithin_le_nhds
theorem local_part(s:Finset ℂ)(n:ℂ→ℕ)(f:Polynomial ℂ)(c:(p:ℂ)→Fin (n p)→ℂ)
    (F:f=∑p∈s,∑j:Fin (n p),C (c p j)*lin p^j.val*poleDen (s.erase p) n)
    {p:ℂ}(P:p∈s):
    ∀ᶠ z:ℂ in 𝓝[≠] p,f.eval z/(poleDen s n).eval z=
      (∑j:Fin (n p),c p j/(z-p)^(n p-j.val))+regularPart s n c p z:=by
  filter_upwards [all_near_away s (p:=p)] with z Z
  rw [partial_eval s n f c F Z,←add_sum_erase s _ P]
  rfl

def firstCoefficient(n:ℂ→ℕ)(c:(p:ℂ)→Fin (n p)→ℂ)(p:ℂ):ℂ:=
  ∑j:Fin (n p),if n p-j.val=1 then c p j else 0

theorem firstCoefficient_simple(n:ℂ→ℕ)(c:(p:ℂ)→Fin (n p)→ℂ){p:ℂ}(N:n p=1):
    ∃j:Fin (n p),firstCoefficient n c p=c p j ∧ ∀ k:Fin (n p),k=j:=by
  let j:Fin (n p):=⟨0,by omega⟩
  have E(k:Fin (n p)):k=j:=Fin.ext (by have K:=k.isLt;change k.val=0;omega)
  refine ⟨j,?_,E⟩
  unfold firstCoefficient
  rw [Finset.sum_eq_single j (fun k _ K=>False.elim (K (E k))) (by simp)]
  simp [j,N]

theorem actual_simple_readout(s:Finset ℂ)(n:ℂ→ℕ)(f:Polynomial ℂ)
    (c:(p:ℂ)→Fin (n p)→ℂ)
    (F:f=∑p∈s,∑j:Fin (n p),C (c p j)*lin p^j.val*poleDen (s.erase p) n)
    {p:ℂ}(P:p∈s)(N:n p=1):
    Tendsto (fun z=> (z-p)*(f.eval z/(poleDen s n).eval z)) (𝓝[≠] p)
      (𝓝 (firstCoefficient n c p)):=by
  obtain ⟨j,J,U⟩:=firstCoefficient_simple n c N
  have V:(fun z:ℂ=>c p j+(z-p)*regularPart s n c p z)
      =ᶠ[𝓝[≠] p] fun z=>(z-p)*(f.eval z/(poleDen s n).eval z):=by
    filter_upwards [local_part s n f c F P,self_mem_nhdsWithin] with z Z E
    rw [Z,Finset.sum_eq_single j (fun k _ K=>False.elim (K (U k))) (by simp)]
    have E0:z-p≠0:=sub_ne_zero.mpr E
    have K:n p-j.val=1:=by have :=j.isLt;omega
    rw [K,pow_one];field_simp [E0]
  have C:ContinuousAt (fun z:ℂ=>c p j+(z-p)*regularPart s n c p z) p:=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul (regularPart_cont s n c p))
  have T:=C.continuousWithinAt (s:=({p}:Set ℂ)ᶜ)
  rw [ContinuousWithinAt] at T
  change Tendsto (fun z:ℂ=>c p j+(z-p)*regularPart s n c p z) (𝓝[≠] p)
    (𝓝 (c p j+(p-p)*regularPart s n c p p)) at T
  rw [sub_self,zero_mul,add_zero] at T
  rw [J]
  exact T.congr' V
end AdS5CFT4.Perturbative.MirrorPolePeriod
#print axioms AdS5CFT4.Perturbative.MirrorPolePeriod.actual_simple_readout
