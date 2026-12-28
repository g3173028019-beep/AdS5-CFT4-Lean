import Mathlib
/-! Periodic pure N=4 SYM on R³×S¹ with vanishing six
scalar VEVs and a regular SU(N) asymptotic Wilson line.
Kraan–van Baal hep-th/9806034 Eq.(3), §4, Dorey hep-th/0011202 §2.
The constituent monopoles use the N affine-root intervals,
including the actual integer wrap of the lifted angle.
No caloron ADHM existence theorem is assumed by these finite
holonomy/cocharacter identities. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.Caloron

abbrev colors(n:ℕ):=Fin (n+1)
def next(n:ℕ):Equiv.Perm (colors n):=finRotate (n+1)
def wrap(n:ℕ)(i:colors n):ℝ:=if i=Fin.last n then 1 else 0

def gap{n:ℕ}(μ:colors n→ℝ)(i:colors n):ℝ:=
  μ (next n i)-μ i+wrap n i

def charge(n:ℕ)(i j:colors n):ℝ:=
  (if j=next n i then 1 else 0)-(if j=i then 1 else 0)

theorem next_last(n:ℕ):next n (Fin.last n)=0:=finRotate_last
theorem next_nonlast{n:ℕ}{i:colors n}(H:i≠Fin.last n):i<next n i:=
  (lt_finRotate_iff_ne_last i).2 H
theorem gap_pos{n:ℕ}{μ:colors n→ℝ}(M:StrictMono μ)(W:μ (Fin.last n)<μ 0+1)(i:colors n):
    0 < gap μ i:=by
  by_cases H:i=Fin.last n
  · subst i
    rw [gap,wrap,if_pos rfl,next_last]
    linarith
  · rw [gap,wrap,if_neg H,add_zero]
    exact sub_pos.mpr (M (next_nonlast H))
theorem gap_sum{n:ℕ}(μ:colors n→ℝ):∑i:colors n,gap μ i=1:=by
  unfold gap wrap
  rw [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp (next n) μ,sub_self]
  simp
theorem charge_trace{n:ℕ}(i:colors n):∑j:colors n,charge n i j=0:=by
  unfold charge
  simp [sum_sub_distrib]
theorem neutral_total{n:ℕ}(j:colors n):∑i:colors n,charge n i j=0:=by
  unfold charge
  rw [sum_sub_distrib,show (∑i:colors n,if j=next n i then (1:ℝ) else 0)=
    ∑i:colors n,if j=i then (1:ℝ) else 0 from Equiv.sum_comp (next n) (fun i:colors n=>if j=i then (1:ℝ) else 0)]
  ring
theorem root_pairing{n:ℕ}(μ σ:colors n→ℝ)(i:colors n):
    ∑j:colors n,σ j*charge n i j=σ (next n i)-σ i:=by
  unfold charge
  simp_rw [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
  simp
theorem selected_gap{n:ℕ}(μ:colors n→ℝ)(i:colors n):
    gap μ i=(∑j:colors n,μ j*charge n i j)+wrap n i:=by
  rw [root_pairing μ μ,gap]

def uniform(n:ℕ)(i:colors n):ℝ:=((i.val:ℝ)-(n:ℝ)/2)/((n:ℝ)+1)
theorem uniform_gap(n:ℕ)(i:colors n):gap (uniform n) i=1/((n:ℝ)+1):=by
  have D:((n:ℝ)+1)≠0:=by positivity
  unfold gap
  by_cases H:i=Fin.last n
  · subst i
    rw [next_last,wrap,if_pos rfl,uniform,uniform]
    simp only [Fin.val_zero,Fin.val_last,Nat.cast_zero]
    field_simp [D];ring
  · have A:=coe_finRotate_of_ne_last H
    change ((next n i).val:ℕ)=i.val+1 at A
    rw [wrap,if_neg H,add_zero,uniform,uniform,A]
    push_cast
    field_simp [D];ring

theorem no_neutral_single{n:ℕ}(P:0<n)(i:colors n):charge n i i= -1:=by
  have H:next n i≠i:=by
    by_cases E:i=Fin.last n
    · subst i;rw [next_last]
      intro J
      have K:=congrArg Fin.val J
      simp at K
      omega
    · exact ne_of_gt (next_nonlast E)
  simp [charge,Ne.symm H]

#print axioms gap_pos
#print axioms gap_sum
#print axioms neutral_total
#print axioms uniform_gap
end AdS5CFT4.Localization.Caloron
