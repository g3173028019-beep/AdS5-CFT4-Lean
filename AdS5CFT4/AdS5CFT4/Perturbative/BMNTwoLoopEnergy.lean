import AdS5CFT4.Perturbative.BMNRangeTwoGraph

/-! # Finite-J perturbation: the endpoint energy must not be dropped

The two endpoint values of the discrete derivative give a genuine two-loop
finite-size correction. The pairing is bilinear: the physical real cosine
mode differs from the complex phase here by a constant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.TwoLoop
open Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
def pair {A : Type*} [CommRing A] (J : ℕ) (f h : ℕ→A) :=∑ r ∈ range (J+1),f r*h r

theorem edge_congr {A : Type*} [CommRing A] (k J r : ℕ) (hr : r≤J) {u v : ℕ→A} (e : ∀r,r≤J→u r=v r) :
    edge k J u r=edge k J v r :=by
  unfold edge;rw [e r hr,e (r-k) (by omega)]
  by_cases h : r+k≤J
  · rw [e _ h]
  · simp [h]

theorem edge_const {A : Type*} [CommRing A] (k J r : ℕ) (c : A) (f : ℕ→A) :
    edge k J (fun r=>c*f r) r=c*edge k J f r :=by
  unfold edge;split_ifs <;>ring

theorem contact_pair {A : Type*} [CommRing A] {J : ℕ} (h : 1≤J) (f g : ℕ→A) :
    pair J f (contact J g)=(f 0-f 1)*(g 0-g 1)+(f J-f (J-1))*(g J-g (J-1)) :=by
  have j : ∀r : ℕ,(r+1=J)↔r=J-1:=by intro r;omega
  simp only [pair,contact,j,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  simp (disch:=omega) [Finset.mem_range,Nat.sub_lt_succ,show 0<J by omega]
  ring

def modeF (z : ℂ) (r : ℕ):=phase z r
theorem mode_edge {J : ℕ} {z : ℂ} (Z : z≠0) (per : z^(J+1)=1) {r : ℕ} (hr : r≤J) :
    edge 1 J (modeF z) r=energy z/2*modeF z r :=by
  have H:=path_wave J r hr z Z per
  change pathH J (modeF z) r=energy z*modeF z r at H
  rw [old_edge] at H;linear_combination H/2

theorem mode_boundary {J : ℕ} (long : 1≤J) {z : ℂ} (Z : z≠0) (per : z^(J+1)=1) :
    modeF z 0-modeF z 1=energy z/2*modeF z 0 ∧
    modeF z J-modeF z (J-1)=energy z/2*modeF z J :=by
  have A:=mode_edge Z per (r:=0) (by omega)
  have B:=mode_edge Z per (r:=J) (by omega)
  simpa [edge,long] using And.intro A B

theorem weighted_row {J : ℕ} (long : 3≤J) {z : ℂ} (Z : z≠0) (per : z^(J+1)=1) :
    pair J (modeF z) (twoRow J (modeF z))=
    -(energy z)^2*(pair J (modeF z) (modeF z)+(modeF z 0)^2+(modeF z J)^2) :=by
  let f:=modeF z
  have E (r : ℕ) (hr : r≤J) : edge 1 J (edge 1 J f) r=(energy z/2)^2*f r :=by
    rw [edge_congr 1 J r hr (v:=fun n=>energy z/2*f n) (fun _ h=>mode_edge Z per h),edge_const,mode_edge Z per hr];ring
  have rowE (r : ℕ) (hr : r≤J) : twoRow J f r= -(energy z)^2*f r-4*contact J f r :=by
    rw [bulk_plus_contact long hr,E r hr];ring
  have h : pair J f (twoRow J f)= -(energy z)^2*pair J f f-4*pair J f (contact J f) :=by
    simp only [pair,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro r hr
    rw [rowE r (by have := Finset.mem_range.mp hr;omega)];ring
  change pair J f (twoRow J f)=_
  rw [h,contact_pair (by omega)]
  obtain ⟨a,b⟩:=mode_boundary (by omega : 1≤J) Z per
  change f 0-f 1=_ at a
  change f J-f (J-1)=_ at b
  rw [a,b];dsimp [f];ring

end AdS5CFT4.Perturbative.BMN.TwoLoop
#print axioms AdS5CFT4.Perturbative.BMN.TwoLoop.weighted_row
