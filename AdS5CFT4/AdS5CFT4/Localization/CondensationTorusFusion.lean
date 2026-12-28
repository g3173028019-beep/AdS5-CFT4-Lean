import AdS5CFT4.Localization.CondensationTorusDual
import AdS5CFT4.Localization.BFFluxFourier
/-! # Genuine finite center fusion on an oriented T³ wall
The physical half-space gauging fusion input is D†D = C, with C the
relative flat two-form slab sum. We derive the actual action of C on
the entire finite electric charge-label wavefunction space, including
arbitrary composite N and the precise gauge volume N². Only the
universal finite center sector is represented, not the SCFT Hilbert space.
-/
open Finset ZMod AddChar Complex
noncomputable section
namespace AdS5CFT4.Localization.CondensationSlab
variable {N:ℕ} [NeZero N]
abbrev State(N:ℕ):=Flux3 N→ℂ
theorem pairing_eq_dot(q a:Flux3 N):pairing3 q a=BFFluxFourier.dot q a:=intersection_pairing q a
def eta(a:Flux3 N)(ψ:State N):State N:=fun q↦stdAddChar (pairing3 q a)*ψ q
def condense(ψ:State N):State N:=fun q↦slabAmplitude (fun B↦eta (cochainEquiv B) ψ q)
theorem eta_group(a b:Flux3 N)(ψ:State N):eta a (eta b ψ)=eta (a+b) ψ:=by
  funext q;unfold eta
  simp_rw [pairing_eq_dot]
  rw [BFFluxFourier.add_right,map_add_eq_mul]
  ring
theorem actual_fusion(ψ:State N)(q:Flux3 N):
    condense ψ q=if q=0 then (N:ℂ)^2*ψ q else 0:=by
  unfold condense
  rw [actual_slab_sum]
  have E:(∑B:RelCochain N 2,eta (cochainEquiv B) ψ q)=∑a:Flux3 N,eta a ψ q:=by
    apply Fintype.sum_equiv (cochainEquiv (N:=N))
    intro B;rfl
  rw [E]
  simp_rw [eta,pairing_eq_dot,←sum_mul]
  rw [BFFluxFourier.multi_char]
  by_cases H:q=0
  · rw [if_pos H,if_pos H]
    have NZ:(N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
    field_simp [NZ] <;> ring
  · simp [H]
def neutralProjector(ψ:State N):State N:=fun q↦if q=0 then ψ q else 0
theorem condense_projector(ψ:State N):condense ψ=(N:ℂ)^2•neutralProjector ψ:=by
  ext q;rw [actual_fusion];simp [neutralProjector]
theorem neutral_idempotent(ψ:State N):neutralProjector (neutralProjector ψ)=neutralProjector ψ:=by
  ext q;by_cases H:q=0 <;> simp [neutralProjector,H]
theorem fusion_twice(ψ:State N):condense (condense ψ)=(N:ℂ)^2•condense ψ:=by
  ext q;rw [actual_fusion];by_cases H:q=0 <;> simp [H,actual_fusion]
theorem fusion_coeff_is_gauge_volume(ψ:State N):
    condense (condense ψ)=slabAmplitude (N:=N) (fun _↦1)•condense ψ:=by
  rw [fusion_twice,trivial_slab_amplitude]
theorem eta_absorbed_left(a:Flux3 N)(ψ:State N):eta a (condense ψ)=condense ψ:=by
  ext q;by_cases H:q=0 <;> simp [eta,H,actual_fusion,intersection_pairing]
theorem eta_absorbed_right(a:Flux3 N)(ψ:State N):condense (eta a ψ)=condense ψ:=by
  ext q;by_cases H:q=0 <;> simp [eta,H,actual_fusion,intersection_pairing]
def chargedDelta(a:Flux3 N):State N:=fun q↦if q=a then 1 else 0
theorem charged_annihilation{a:Flux3 N}(H:a≠0):condense (chargedDelta a)=0:=by
  ext q
  by_cases Q:q=0
  · subst q;simp [actual_fusion,chargedDelta,H.symm]
  · simp [actual_fusion,Q]
theorem nonzero_charge(N:ℕ)[NeZero N](H:1<N):∃a:Flux3 N,a≠0:=by
  letI : Fact (1<N):=⟨H⟩
  refine ⟨fun _↦1,?_⟩
  intro E
  have J:=congrFun E (0:Fin 3)
  exact one_ne_zero J
theorem condense_zero:condense (0:State N)=0:=by
  ext q;simp [actual_fusion]
theorem condensation_not_injective(H:1<N):¬Function.Injective (condense (N:=N)):=by
  obtain ⟨a,A⟩:=nonzero_charge N H
  intro I
  have E:condense (chargedDelta a)=condense (0:State N):=by rw [charged_annihilation A,condense_zero]
  have Q:=congrFun (I E) a
  simp [chargedDelta] at Q
/-- A pair of putative inverse-like walls cannot both be injective if
their composition is this true center-condensation operator. -/
theorem fusion_obstruction(H:1<N)(D Dbar:State N→State N)
    (F:∀ψ,Dbar (D ψ)=condense ψ):
    ¬(Function.Injective D ∧ Function.Injective Dbar):=by
  rintro ⟨I,J⟩
  apply condensation_not_injective H
  intro ψ ξ E
  apply I
  apply J
  simpa only [F] using E
#print axioms actual_fusion
#print axioms fusion_coeff_is_gauge_volume
#print axioms charged_annihilation
#print axioms condensation_not_injective
#print axioms fusion_obstruction
end AdS5CFT4.Localization.CondensationSlab
