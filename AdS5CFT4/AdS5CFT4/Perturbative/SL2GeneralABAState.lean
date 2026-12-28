import AdS5CFT4.Perturbative.SL2GeneralABAEndpoint
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The literal ordered full-chain C(u) creation product on the physical
vacuum. Occupation degree is exact by the preceding aux path telescoping.
A single measured endpoint coefficient gives genuine nonzero for
arbitrary length L+1, arbitrary number of real rapidities, without
importing a Gaudin norm or assuming Bethe completeness. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.GeneralABA
open Complex Finset

def Occ(L m:ℕ):Type:={r:Fin (L+1)→Fin (m+1)//(∑j,(r j).val)=m}
instance (L m:ℕ):Fintype (Occ L m):=by unfold Occ;infer_instance
instance (L m:ℕ):DecidableEq (Occ L m):=Classical.decEq _

def values {L m:ℕ}(r:Occ L m):Fin (L+1)→ℕ:=fun i=>(r.val i).val

def endpointOcc(L m:ℕ):Occ L m:=
  ⟨fun j=>⟨concentrated m j,by unfold concentrated;split <;>omega⟩,concentrated_degree L m⟩

theorem endpoint_values(L m:ℕ):values (endpointOcc L m)=concentrated m:=rfl

theorem values_injective(L m:ℕ):Function.Injective (@values L m):=by
  intro r s H
  apply Subtype.ext
  funext i
  exact Fin.ext (congrFun H i)

def create {L m:ℕ}(u:ℂ)(ψ:Occ L m→ℂ)(s:Occ L (m+1)):ℂ:=
  ∑r:Occ L m,monWeight u (values r) (values s)*ψ r

def vacuum(L:ℕ):Occ L 0→ℂ:=fun r=>if r=endpointOcc L 0 then 1 else 0

theorem create_endpoint {L m:ℕ}(u:ℂ)(ψ:Occ L m→ℂ):
    create u ψ (endpointOcc L (m+1))=I*((m:ℂ)+1)*(u+I/2)^L*ψ (endpointOcc L m):=by
  unfold create
  rw [sum_eq_single (endpointOcc L m)]
  · rw [endpoint_values,endpoint_values,endpoint_monWeight]
  · intro r _ N
    have Z:monWeight u (values r) (values (endpointOcc L (m+1)))=0:=by
      by_contra H
      apply N
      apply values_injective L m
      rw [endpoint_values] at H ⊢
      exact only_endpoint_input r.prop H
    rw [Z,zero_mul]
  · simp

def abaState(L:ℕ):(us:List ℝ)→Occ L us.length→ℂ
  | []=>vacuum L
  | u::us=>create (u:ℂ) (abaState L us)

def endpointFormula(L:ℕ)(us:List ℝ):ℂ:=
  I^us.length*(us.length.factorial:ℂ)*((us.map fun u:ℝ=>((u:ℂ)+I/2)^L).prod)

theorem actual_aba_endpoint(L:ℕ)(us:List ℝ):
    abaState L us (endpointOcc L us.length)=endpointFormula L us:=by
  induction us with
  | nil=>simp [abaState,vacuum,endpointFormula]
  | cons u us IH=>
    change create (u:ℂ) (abaState L us) (endpointOcc L (us.length+1))=_
    rw [create_endpoint,IH]
    unfold endpointFormula
    simp only [List.length_cons,List.map_cons,List.prod_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    ring

theorem endpointFormula_nonzero(L:ℕ)(us:List ℝ):endpointFormula L us≠0:=by
  have P:(us.map fun u:ℝ=>((u:ℂ)+I/2)^L).prod≠0:=by
    induction us with
    | nil=>simp
    | cons u us IH=>
      simp only [List.map_cons,List.prod_cons]
      apply mul_ne_zero _ IH
      apply pow_ne_zero
      intro H
      have E:=congrArg Complex.im H
      norm_num [Complex.add_im,Complex.div_ofNat_im] at E
  unfold endpointFormula
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (by exact_mod_cast Nat.factorial_ne_zero us.length)) P

theorem actual_all_length_aba_nonzero(L:ℕ)(us:List ℝ):abaState L us≠0:=by
  intro H
  have E:=congrFun H (endpointOcc L us.length)
  change abaState L us (endpointOcc L us.length)=0 at E
  rw [actual_aba_endpoint] at E
  exact endpointFormula_nonzero L us E

#print axioms actual_aba_endpoint
#print axioms actual_all_length_aba_nonzero
end AdS5CFT4.Perturbative.SL2.GeneralABA
