import AdS5CFT4.Localization.CondensationInterval
import AdS5CFT4.Localization.CondensationTorusDual
/-! # Actual slab two-form gauging under arbitrary interval subdivision
The spatial torus differential is zero from the periodic cube incidence,
but the relative interval differential is not. The two-form cochain has
horizontal torus faces at interior vertices and mixed edge strips.
Flatness kills the horizontal part (true relative interval δ injective);
the mixed fields are free edge cochains modulo actual δ-image. Gauge-
of-gauge and one-gauge cardinalities are counted before dividing.
This proves the selected finite state-sum is unchanged by subdivision.
-/
open Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.CondensationSlab
variable {N:ℕ} [NeZero N]
abbrev HFields(N m:ℕ):=Fin 3→Interior N m
abbrev MFields(N m:ℕ):=Fin 3→Edges N m
abbrev RTwo(N m:ℕ):=HFields N m×MFields N m
abbrev ROne(N m:ℕ):=HFields N m×Edges N m
def flatRef{m:ℕ}(B:RTwo N m):Prop:=∀i,edgeDelta (B.1 i)=0
def gaugeZero{m:ℕ}(v:Interior N m):ROne N m:=(0,edgeDelta v)
def gaugeOne{m:ℕ}(Λ:ROne N m):RTwo N m:=(0,fun i↦edgeDelta (Λ.1 i))
def actRef{m:ℕ}(Λ:ROne N m)(B:RTwo N m):RTwo N m:=B+gaugeOne Λ
def fluxRef{m:ℕ}(B:RTwo N m):Flux3 N:=fun i↦edgeSum (B.2 i)
theorem delta_zero(m:ℕ):edgeDelta (0:Interior N m)=0:=by
  simpa using delta_sub (0:Interior N m) 0
theorem boundary_square(m:ℕ)(v:Interior N m):gaugeOne (gaugeZero v)=0:=by
  simp [gaugeOne,gaugeZero,delta_zero,←Pi.zero_def]
theorem horizontal_zero{m:ℕ}(B:RTwo N m)(H:flatRef B):B.1=0:=by
  funext i;exact delta_zero_implies _ (H i)
theorem edge_sum_add{m:ℕ}(e f:Edges N m):edgeSum (e+f)=edgeSum e+edgeSum f:=by
  unfold edgeSum
  simp only [Pi.add_apply,sum_add_distrib]
theorem flux_action{m:ℕ}(Λ:ROne N m)(B:RTwo N m):
    fluxRef (actRef Λ B)=fluxRef B:=by
  funext i
  simp [fluxRef,actRef,gaugeOne,edge_sum_add,delta_sum_zero]
theorem flux_class_iff{m:ℕ}(B C:RTwo N m)(HB:flatRef B)(HC:flatRef C):
    (∃Λ:ROne N m,actRef Λ B=C)↔fluxRef B=fluxRef C:=by
  constructor
  · rintro ⟨Λ,H⟩
    rw [←H,flux_action]
  · intro H
    have M(i:Fin 3):∃v:Interior N m,edgeDelta v=C.2 i-B.2 i:=by
      apply delta_surj_zero
      unfold edgeSum
      simp_rw [Pi.sub_apply]
      rw [sum_sub_distrib]
      have E:=congrFun H i
      unfold fluxRef edgeSum at E
      rw [E,sub_self]
    choose A hA using M
    refine ⟨(A,0),?_⟩
    apply Prod.ext
    · simp [actRef,gaugeOne,horizontal_zero B HB,horizontal_zero C HC]
    · funext i
      simp [actRef,gaugeOne,hA i]
theorem gauge_kernel{m:ℕ}(L:ROne N m):gaugeOne L=0↔L.1=0:=by
  constructor
  · intro H
    have E:=congrArg Prod.snd H
    funext i
    exact delta_zero_implies _ (congrFun E i)
  · intro H
    simp [gaugeOne,H,delta_zero,←Pi.zero_def]
theorem gauge_of_gauge_iff{m:ℕ}(L K:ROne N m):
    (∃v:Interior N m,L+gaugeZero v=K)↔L.1=K.1∧edgeSum L.2=edgeSum K.2:=by
  constructor
  · rintro ⟨v,E⟩
    constructor
    · have H:=congrArg Prod.fst E
      simpa [gaugeZero] using H
    · have H:=congrArg (fun p:ROne N m↦edgeSum p.2) E
      simpa [gaugeZero,edge_sum_add,delta_sum_zero] using H
  · rintro ⟨H,J⟩
    have E:edgeSum (K.2-L.2)=0:=by
      unfold edgeSum at *
      simp_rw [Pi.sub_apply]
      rw [sum_sub_distrib,J,sub_self]
    obtain ⟨v,V⟩:=delta_surj_zero _ E
    refine ⟨v,?_⟩
    apply Prod.ext
    · simpa [gaugeZero] using H
    · simp [gaugeZero,V]
#print axioms gauge_of_gauge_iff
def FlatRef(N m:ℕ):Type:={B:RTwo N m // flatRef B}
instance flatRefFintype(m:ℕ):Fintype (FlatRef N m):=by
  classical
  unfold FlatRef
  infer_instance
def flatRefEquiv(m:ℕ):FlatRef N m≃MFields N m where
  toFun B:=B.val.2
  invFun e:=⟨(0,e),fun i↦delta_zero m⟩
  left_inv B:=by
    apply Subtype.ext
    apply Prod.ext
    · exact (horizontal_zero B.val B.property).symm
    · rfl
  right_inv e:=rfl
def mixedEquiv(m:ℕ):MFields N m≃HFields N m×Flux3 N where
  toFun e:=(fun i↦(edgeEquivSum (N:=N) m (e i)).1,fun i↦(edgeEquivSum (N:=N) m (e i)).2)
  invFun p:=fun i↦(edgeEquivSum (N:=N) m).symm (p.1 i,p.2 i)
  left_inv e:=by funext i;simp
  right_inv p:=by apply Prod.ext <;> funext i <;> simp
theorem mixed_flux_preserved(m:ℕ)(B:FlatRef N m):
    ((mixedEquiv (N:=N) m) (flatRefEquiv m B)).2=fluxRef B.val:=rfl
theorem interior_card(m:ℕ):Fintype.card (Interior N m)=N^m:=by simp [Fintype.card_pi]
theorem edges_card(m:ℕ):Fintype.card (Edges N m)=N^(m+1):=by simp [Fintype.card_pi]
theorem horizontal_card(m:ℕ):Fintype.card (HFields N m)=N^(3*m):=by
  rw [Fintype.card_pi]
  simp [interior_card,←pow_mul,Nat.mul_comm]
theorem gauge_one_card(m:ℕ):Fintype.card (ROne N m)=N^(3*m+(m+1)):=by
  rw [Fintype.card_prod,horizontal_card,edges_card]
  exact (pow_add N (3*m) (m+1)).symm
def refinedVolume(m:ℕ):ℂ:=
  (Fintype.card (Interior N m):ℂ)/(Fintype.card (ROne N m):ℂ)
theorem volume_times_fiber(m:ℕ):
    refinedVolume (N:=N) m*(Fintype.card (HFields N m):ℂ)=1/(N:ℂ):=by
  rw [refinedVolume,interior_card,gauge_one_card,horizontal_card]
  push_cast
  have H:(N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
  rw [pow_add,pow_succ]
  field_simp [pow_ne_zero _ H,H] <;> ring
def refinedAmplitude(m:ℕ)(f:Flux3 N→ℂ):ℂ:=
    refinedVolume (N:=N) m*∑B:FlatRef N m,f (fluxRef B.val)
theorem actual_refined_sum(m:ℕ)(f:Flux3 N→ℂ):refinedAmplitude m f=1/(N:ℂ)*∑a,f a:=by
  classical
  unfold refinedAmplitude
  have E:(∑B:FlatRef N m,f (fluxRef B.val))=∑p:HFields N m×Flux3 N,f p.2:=by
    apply Fintype.sum_equiv ((flatRefEquiv (N:=N) m).trans (mixedEquiv m))
    intro B
    rw [Equiv.trans_apply,mixed_flux_preserved]
  rw [E,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,volume_times_fiber]
theorem subdivision_invariant(m:ℕ)(f:Flux3 N→ℂ):
    refinedAmplitude m f=slabAmplitude (fun B↦f (cochainEquiv B)):=by
  rw [actual_refined_sum,actual_slab_sum]
  congr 1
  symm
  apply Fintype.sum_equiv (cochainEquiv (N:=N))
  intro B;rfl
#print axioms flux_class_iff
#print axioms volume_times_fiber
#print axioms actual_refined_sum
#print axioms subdivision_invariant
end AdS5CFT4.Localization.CondensationSlab
