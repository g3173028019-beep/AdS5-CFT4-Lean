import AdS5CFT4.Gauge.CartanDualParentBoundary
import AdS5CFT4.Gauge.CartanDualHodge
/-! Connect the actual ordered-coordinate exterior components to
the already verified increasing-subset Lorentz Hodge basis. All
ten 2+3 complementary pairs are enumerated; no fitted factor
or hidden factorial in passing to the parent action. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open Finset Complex
open CartanChiral (Two One)
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot Coeff sort5)
open scoped BigOperators

def c2(F:Two)(I:Slot):ℂ:=
  if I={0,1} then F 0 1 else if I={0,2} then F 0 2 else if I={0,3} then F 0 3 else
  if I={0,4} then F 0 4 else if I={1,2} then F 1 2 else if I={1,3} then F 1 3 else
  if I={1,4} then F 1 4 else if I={2,3} then F 2 3 else if I={2,4} then F 2 4 else
  if I={3,4} then F 3 4 else 0

def c3(D:Three)(I:Slot):ℂ:=
  if Iᶜ={0,1} then D 2 3 4 else if Iᶜ={0,2} then D 1 3 4 else if Iᶜ={0,3} then D 1 2 4 else
  if Iᶜ={0,4} then D 1 2 3 else if Iᶜ={1,2} then D 0 3 4 else if Iᶜ={1,3} then D 0 2 4 else
  if Iᶜ={1,4} then D 0 2 3 else if Iᶜ={2,3} then D 0 1 4 else if Iᶜ={2,4} then D 0 1 3 else
  if Iᶜ={3,4} then D 0 1 2 else 0

def pairs:Finset Slot:={{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}}
set_option maxRecDepth 6000 in
theorem actual_pairs:(Finset.univ:Finset Slot).filter (fun I=>I.card=2)=pairs:=by decide

def pairAt(i:Fin 10):Slot:=![{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}] i
theorem pairAt_injective:Function.Injective pairAt:=by decide
theorem actual_pair_image:pairs=(Finset.univ:Finset (Fin 10)).image pairAt:=by decide

def shuffleTable(I:Slot):ℤ:=
  if I={0,1} then 1 else if I={0,2} then -1 else if I={0,3} then 1 else if I={0,4} then -1 else
  if I={1,2} then 1 else if I={1,3} then -1 else if I={1,4} then 1 else if I={2,3} then 1 else
  if I={2,4} then -1 else 1
set_option maxRecDepth 6000 in
theorem actual_shuffle_table:∀I:Slot,I.card=2→sort5 I Iᶜ=shuffleTable I:=by decide

theorem actual_basis_pair(F:Two)(D:Three):w23 (c2 F) (c3 D)=(w23r F D:ℂ):=by
  unfold w23
  rw [←sum_filter]
  rw [actual_pairs]
  have P:∀I∈pairs,I.card=2:=by
    intro I h
    rw [←actual_pairs] at h
    exact (mem_filter.mp h).2
  have E:(∑I∈pairs,(sort5 I Iᶜ:ℂ)*c2 F I*c3 D Iᶜ)=
      ∑I∈pairs,(shuffleTable I:ℂ)*c2 F I*c3 D Iᶜ:=by
    apply sum_congr rfl;intro I h;rw [actual_shuffle_table I (P I h)]
  rw [E,actual_pair_image,Finset.sum_image (fun i _ j _ h=>pairAt_injective h)]
  unfold w23r c2 c3 shuffleTable
  simp only [compl_compl,Fin.sum_univ_succ,pairAt]
  simp (config := {decide := true}) <;>push_cast <;>ring

#print axioms actual_pairs
#print axioms actual_basis_pair
end AdS5CFT4.Gauge.CartanDual
