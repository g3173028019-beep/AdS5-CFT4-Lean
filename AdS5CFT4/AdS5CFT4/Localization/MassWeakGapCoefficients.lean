import AdS5CFT4.Localization.JointHermiteGapMomentLimit
import Mathlib.Data.Nat.Choose.Vandermonde
/-! # Exact double-semicircle moments
The true measured difference moment is the product of two
successive Catalan factorial ratios by finite Vandermonde
convolution, not a fitted estimate of planar coefficients.
-/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.MassWeakSeries
def cat(k:ℕ):ℝ:=((2*k).factorial:ℝ)/(k.factorial*(k+1).factorial:ℝ)

theorem sum_even_only(f:ℕ→ℝ)(H:∀j,f (2*j+1)=0)(k:ℕ):
    (∑i∈range (2*k+1),f i)=∑i∈range (k+1),f (2*i):=by
  induction k with
  | zero=>simp
  | succ k IH=>
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,sum_range_succ,sum_range_succ,H,add_zero,IH,sum_range_succ]
    conv_rhs => rw [sum_range_succ,sum_range_succ]
    rw [show 2*k+2=2*(k+1) by omega]

theorem gap_even_raw(k:ℕ):
    PlanarGap.average (fun z↦z^(2*k))=
      ∑ j∈range (k+1),((2*k).choose (2*j):ℝ)*cat j*cat (k-j):=by
  rw [JointHermite.planar_gap_power_eq]
  let f:=fun i:ℕ↦JointHermite.binomial (2*k) i*(semicircle (fun z↦z^i)*semicircle (fun z↦z^(2*k-i)))
  change (∑i∈range (2*k+1),f i)=_
  rw [sum_even_only f (fun j↦by unfold f;rw [semicircle_odd_moment];ring)]
  apply sum_congr rfl
  intro j J
  have B:j≤k:=mem_range_succ_iff.mp J
  unfold f JointHermite.binomial cat
  rw [show 2*k-2*j=2*(k-j) by omega,semicircle_even_moment,semicircle_even_moment,
    show 2*j+2*k=2*(j+k) by omega,pow_mul]
  norm_num;ring

theorem choose_fact(n j:ℕ)(J:j≤n):
    ((n.choose j:ℕ):ℝ)*(j.factorial:ℝ)*((n-j).factorial:ℝ)=(n.factorial:ℝ):=
  by exact_mod_cast Nat.choose_mul_factorial_mul_factorial J

theorem term_vander(k j:ℕ)(J:j≤k):
    ((2*k).choose (2*j):ℝ)*cat j*cat (k-j)=
    ((2*k).factorial:ℝ)/(k.factorial*(k+2).factorial:ℝ)*
       ((k.choose j:ℝ)*((k+2).choose (j+1):ℝ)):=by
  have A:=choose_fact (2*k) (2*j) (by omega)
  have B:=choose_fact k j J
  have C:=choose_fact (k+2) (j+1) (by omega)
  have E:2*k-2*j=2*(k-j):=by omega
  have F:k+2-(j+1)=k-j+1:=by omega
  rw [E] at A
  rw [F] at C
  have B0:0 < (j.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos j
  have B1:0 < ((k-j).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (k-j)
  have C0:0 < ((j+1).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (j+1)
  have C1:0 < ((k-j+1).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (k-j+1)
  have D0:0 < (k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have D1:0 < ((k+2).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (k+2)
  have U:((k.choose j:ℕ):ℝ)=k.factorial/(j.factorial*(k-j).factorial:ℝ):=by
    apply (eq_div_iff (by positivity)).2
    nlinarith only [B]
  have V:(((k+2).choose (j+1):ℕ):ℝ)=(k+2).factorial/((j+1).factorial*(k-j+1).factorial:ℝ):=by
    apply (eq_div_iff (by positivity)).2
    nlinarith only [C]
  unfold cat
  rw [U,V]
  calc
    _=(((2*k).choose (2*j):ℝ)*((2*j).factorial:ℝ)*((2*(k-j)).factorial:ℝ))/
      ((j.factorial:ℝ)*(j+1).factorial*(k-j).factorial*(k-j+1).factorial):=by ring
    _=_:=by rw [A];field_simp [B0.ne',B1.ne',C0.ne',C1.ne',D0.ne',D1.ne'] <;>ring

theorem vander_sum(k:ℕ):
    (∑j∈range (k+1),(k.choose j:ℝ)*((k+2).choose (j+1):ℝ))=((2*k+2).choose (k+1):ℝ):=by
  have E:=Nat.add_choose_eq k (k+2) (k+1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at E
  rw [show k+(k+2)=2*k+2 by omega,sum_range_succ,Nat.choose_eq_zero_of_lt (by omega: k<k+1),zero_mul,add_zero] at E
  have F(j:ℕ)(J:j∈range (k+1)): (k+2).choose (k+1-j)=(k+2).choose (j+1):=by
    have H:=mem_range_succ_iff.mp J
    rw [←Nat.choose_symm (by omega:j+1≤k+2),show k+2-(j+1)=k+1-j by omega]
  have E':(2*k+2).choose (k+1)=∑j∈range (k+1),k.choose j*(k+2).choose (j+1):=by
    rw [E];apply sum_congr rfl;intro j J;rw [F j J]
  exact_mod_cast E'.symm

theorem gap_even_exact(k:ℕ):
    PlanarGap.average (fun z↦z^(2*k))=cat k*cat (k+1):=by
  rw [gap_even_raw]
  calc
    _=∑j∈range (k+1),((2*k).factorial:ℝ)/(k.factorial*(k+2).factorial:ℝ)*
      ((k.choose j:ℝ)*((k+2).choose (j+1):ℝ)):=by
      apply sum_congr rfl;intro j J;exact term_vander k j (mem_range_succ_iff.mp J)
    _=((2*k).factorial:ℝ)/(k.factorial*(k+2).factorial:ℝ)*((2*k+2).choose (k+1):ℝ):=by rw [←mul_sum,vander_sum]
    _=_:=by
      have A:=choose_fact (2*k+2) (k+1) (by omega)
      rw [show 2*k+2-(k+1)=k+1 by omega] at A
      have B:((2*k+2).choose (k+1):ℝ)=(2*k+2).factorial/((k+1).factorial*(k+1).factorial:ℝ):=by
        apply (eq_div_iff (by positivity)).2;nlinarith only [A]
      rw [B];unfold cat
      rw [show 2*(k+1)=2*k+2 by omega,show k+1+1=k+2 by omega]
      ring
#print axioms gap_even_exact
end AdS5CFT4.Localization.MassWeakSeries
