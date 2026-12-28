import AdS5CFT4.SUSY.ScalarBarnesResidues

/-! # Every isolated residue of the true scalar Γ projector, all twists
Read the pole packet against the Newton basis (s/2−2) descending q;
each individual pole was just proved from the original Gamma quotient.
A signed binomial finite difference evaluates the packet *including*
all low-endpoint zeros at q>n. This derives the entire scalar CFT
normalization used in the tree-to-loop Mellin polynomial reconstruction. -/
open Finset
noncomputable section
namespace AdS5CFT4.SUSY.StringTowers
open TwistFour

def packet (n:ℕ)(f:ℝ→ℝ):=∑j∈range (n+1),res n j*f j
def comb (n q:ℕ):=fac (n+5+q)/fac n*((n+5).choose (q+5):ℝ)
def pref (n:ℕ):=(n+3:ℝ)/((2*n+5)*(2*n+7))
def inverse (n:ℕ)(f:ℝ→ℝ):= -pref n/4*packet n (fun x↦f (4+2*x))

theorem falling_nat (n q:ℕ):fall n q=(n.descFactorial q:ℝ):=by
  induction q with
  | zero=>simp [fall]
  | succ q ih=>
    rw [fall,ih,Nat.descFactorial_succ];push_cast
    by_cases l:q≤n
    · rw [Nat.cast_sub l]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge l)]

theorem bin_factor {n k:ℕ}(h:k≤n):(n.choose k:ℝ)=fac n/(fac k*fac (n-k)):=by
  apply (eq_div_iff (mul_ne_zero (fp k).ne' (fp _).ne')).mpr;rw [←mul_assoc]
  unfold fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

theorem fall_factor {n k:ℕ}(h:k≤n):fall n k=fac n/fac (n-k):=by
  rw [falling_nat];apply (eq_div_iff (fp _).ne').mpr;rw [mul_comm]
  unfold fac
  exact_mod_cast Nat.factorial_mul_descFactorial h

theorem term {n j:ℕ}(J:j≤n)(q:ℕ):
   res n j*fall j q=(fac (n+5+q)/fac n)*(signedBin n j*((n+5+j).choose (n+5+q):ℝ)):=by
  by_cases Q:q≤j
  · have le:n+5+q≤n+5+j:=by omega
    rw [fall_factor Q,bin_factor le,show n+5+j-(n+5+q)=j-q by omega]
    unfold res signedBin;rw [bin_factor J];field_simp [(fp _).ne'] <;>ring
  · rw [falling_nat,Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge Q),
      Nat.choose_eq_zero_of_lt (show n+5+j<n+5+q by omega)];simp

theorem packet_value (n q:ℕ):packet n (fun x↦fall x q)=comb n q:=by
  unfold packet comb
  rw [sum_congr rfl (fun j hj↦term (Nat.lt_succ_iff.mp (mem_range.mp hj)) q),←mul_sum]
  have N:=newton n (q+5) (n+5)
  rw [show n+5+q=n+(q+5) by omega,N]

theorem product5 (n:ℕ):fac (n+5)=k5 n*fac n:=by
  rw [fs (n+4),fs (n+3),fs (n+2),fs (n+1),fs n];unfold k5;push_cast;ring

theorem comb_edge (n:ℕ):pref n*comb n 0=norm₀ n:=by
  unfold pref comb norm₀;simp only [Nat.add_zero,Nat.zero_add]
  rw [bin_factor (show 5≤n+5 by omega),show n+5-5=n by omega,product5]
  norm_num [fac,Nat.factorial];field_simp [(by exact_mod_cast Nat.factorial_ne_zero n:(n.factorial:ℝ)≠0)] <;>ring

theorem comb_rec (n q:ℕ):comb n (q+1)=(spec n-node q)/(q+6:ℝ)*comb n q:=by
  by_cases Q:q≤n
  · have L:q+5≤n+5:=by omega
    have C:((n+5).choose ((q+5)+1):ℝ)*(((q+5)+1:ℕ):ℝ)=((n+5).choose (q+5):ℝ)*((n+5-(q+5):ℕ):ℝ):=by
      exact_mod_cast Nat.choose_succ_right_eq (n+5) (q+5)
    rw [Nat.cast_sub L] at C;push_cast at C
    unfold comb spec node;rw [show n+5+(q+1)=(n+5+q)+1 by omega,fs (n+5+q),show q+1+5=(q+5)+1 by omega];push_cast
    field_simp [(fp n).ne'];linear_combination (n+q+6:ℝ)*fac (n+5+q)*C
  · simp [comb,Nat.choose_eq_zero_of_lt (show n+5<q+5 by omega),Nat.choose_eq_zero_of_lt (show n+5<q+1+5 by omega)]

theorem derivation (n q:ℕ):inverse n (M q)=rho n q:=by
  have K:pref n*comb n q=rho n q:=by
    induction q with
    | zero=>simpa [rho,relative] using comb_edge n
    | succ q ih=>rw [comb_rec];unfold rho at ih ⊢;rw [relative]
                 linear_combination ((spec n-node q)/(q+6:ℝ))*ih
  rw [←K,←packet_value];unfold inverse packet;unfold M
  simp_rw [show ∀j:ℕ,(4+2*(j:ℝ))/2-2=j by intro j;ring,
    show ∀a b:ℝ,a*(-4*b)= -4*(a*b) by intros;ring,←mul_sum];ring

#print axioms packet_value
#print axioms derivation
end AdS5CFT4.SUSY.StringTowers
