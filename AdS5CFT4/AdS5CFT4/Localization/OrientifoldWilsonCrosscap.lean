import AdS5CFT4.Localization.OrientifoldWilson
import AdS5CFT4.Localization.Planar
/-! # Exact parity sum and difference of the physical normalized loops
Use the actually measured finite-rank root Gaussian results,
then define their analytic variance-g expressions on ℝ. Pascal's
identity yields the true derivative of the difference of two
adjacent Laguerre polynomials. As a consequence the actual
SO-even/Sp normalized-loop difference is exactly the variance
integral of the U(2n) loop, not a fitted crosscap term.
The formula is the mathematical content of Fiol et al. Eq.3.5–3.7.
No generic statement that all other observables lack a particular
nonorientable worldsheet contribution is inferred.
-/
noncomputable section
open Real Polynomial Finset MeasureTheory Filter
open scoped Topology Interval
namespace AdS5CFT4.Localization.OrientifoldWilsonCrosscap
open OrientifoldWilson

def lagPos(n:ℕ)(g:ℝ):ℝ:=(laguerre n).eval (-g)
def orb(n:ℕ)(g:ℝ):ℝ:=exp (g/2)*lagPos n g
def parityLoop(e n:ℕ)(g:ℝ):ℝ:=(∑j∈range n,orb (2*j+e) g)/n
def unitaryLoop(n:ℕ)(g:ℝ):ℝ:=(∑j∈range n,orb j g)/n

theorem orbit_formula(n:ℕ){g:ℝ}(G:0 ≤ g):orb n g=orbital n (sqrt g):=by
  rw [orbital_laguerre,sq_sqrt G];rfl
theorem SO_measured{n:ℕ}(N:0<n){g:ℝ}(G:0 ≤ g):evenSO n (sqrt g)=parityLoop 0 n g:=by
  rw [exact_evenSO N,sq_sqrt G]
  unfold parityLoop orb lagPos
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j:ℕ↦(laguerre (2*j)).eval (-g)) n]
  simp
theorem Sp_measured{n:ℕ}(N:0<n){g:ℝ}(G:0 ≤ g):symplectic n (sqrt g)=parityLoop 1 n g:=by
  rw [exact_symplectic N,exact_oddRoot N,sq_sqrt G]
  unfold parityLoop orb lagPos
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j:ℕ↦(laguerre (2*j+1)).eval (-g)) n]
theorem U_measured(n:ℕ){g:ℝ}(G:0 ≤ g):wilson n (sqrt g)=unitaryLoop n g:=by
  rw [wilson_finite_laguerre,sq_sqrt G]
  unfold unitaryLoop orb lagPos
  rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun j:ℕ↦(laguerre j).eval (-g)) n]

theorem sum_pairs(n:ℕ)(f:ℕ→ℝ):
    (∑j∈range (2*n),f j)=(∑j∈range n,f (2*j))+(∑j∈range n,f (2*j+1)):=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ]
    ring
theorem true_sum{n:ℕ}(N:0<n)(g:ℝ):
    parityLoop 0 n g+parityLoop 1 n g=2*unitaryLoop (2*n) g:=by
  unfold parityLoop unitaryLoop
  simp only [add_zero]
  rw [sum_pairs]
  push_cast
  ring

theorem lagPos_sum(n:ℕ)(g:ℝ):lagPos n g=∑k∈range (n+1),(n.choose k:ℝ)*g^k/k.factorial:=
  laguerre_negative n g
theorem lagAdjacent(n:ℕ)(g:ℝ):lagPos (n+1) g-lagPos n g=
    ∑k∈range (n+1),(n.choose k:ℝ)*g^(k+1)/(k+1).factorial:=by
  rw [lagPos_sum,lagPos_sum]
  have E:(∑k∈range (n+1),(n.choose k:ℝ)*g^k/k.factorial)=
      ∑k∈range (n+1+1),(n.choose k:ℝ)*g^k/k.factorial:=by
    symm
    rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega:n<n+1)]
    simp
  rw [E,←sum_sub_distrib,sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,Nat.factorial_zero,div_one,sub_self,add_zero,zero_add]
  apply sum_congr rfl;intro k _
  rw [Nat.choose_succ_succ',Nat.cast_add]
  ring
theorem lagAdjacent_derivative(n:ℕ)(g:ℝ):
    HasDerivAt (fun g↦lagPos (n+1) g-lagPos n g) (lagPos n g) g:=by
  simp_rw [lagAdjacent]
  rw [lagPos_sum]
  apply HasDerivAt.fun_sum
  intro k _
  have D:=(((hasDerivAt_id' g).pow (k+1)).const_mul (n.choose k:ℝ)).div_const ((k+1).factorial:ℝ)
  convert D using 1
  simp only [Nat.add_sub_cancel_right,Nat.cast_add,Nat.cast_one,Nat.factorial_succ,Nat.cast_mul,
    one_mul,mul_one]
  field_simp
  <;>ring

theorem orbitAdjacent_derivative(n:ℕ)(g:ℝ):
    HasDerivAt (fun g↦orb (n+1) g-orb n g) ((orb (n+1) g+orb n g)/2) g:=by
  have E:=((hasDerivAt_id' g).div_const 2).exp
  have D:=E.mul (lagAdjacent_derivative n g)
  have H:(fun g:ℝ↦orb (n+1) g-orb n g)=(fun g↦exp (g/2)*(lagPos (n+1) g-lagPos n g)):=by
    funext g;unfold orb;ring
  rw [H]
  convert D using 1
  unfold orb;ring
theorem actual_difference_derivative{n:ℕ}(N:0<n)(g:ℝ):
    HasDerivAt (fun g↦parityLoop 1 n g-parityLoop 0 n g) (unitaryLoop (2*n) g) g:=by
  have F:(fun g↦parityLoop 1 n g-parityLoop 0 n g)=
      (fun g↦(∑j∈range n,(orb (2*j+1) g-orb (2*j) g))/n):=by
    funext g
    unfold parityLoop
    simp only [add_zero, sum_sub_distrib]
    ring
  rw [F]
  have D:= (HasDerivAt.fun_sum (u:=range n) (fun j _↦orbitAdjacent_derivative (2*j) g)).div_const (n:ℝ)
  convert D using 1
  unfold unitaryLoop
  rw [sum_pairs,←sum_div,sum_add_distrib]
  push_cast
  ring
theorem lag_zero(n:ℕ):lagPos n 0=1:=by
  rw [lagPos_sum,sum_range_succ']
  simp
theorem parityLoop_zero{n:ℕ}(N:0<n)(e:ℕ):parityLoop e n 0=1:=by
  simp [parityLoop,orb,lag_zero,N.ne']

theorem genuine_crosscap_integral{n:ℕ}(N:0<n)(g:ℝ):
    parityLoop 1 n g-parityLoop 0 n g=∫v in (0:ℝ)..g,unitaryLoop (2*n) v:=by
  have C:Continuous (unitaryLoop (2*n)):=by unfold unitaryLoop orb lagPos;fun_prop
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _↦actual_difference_derivative N x) (C.intervalIntegrable 0 g)
  rw [parityLoop_zero N,parityLoop_zero N,sub_self,sub_zero] at H
  exact H.symm
theorem measured_even_odd{n:ℕ}(N:0<n){g:ℝ}(G:0 ≤ g):
    evenSO n (sqrt g)=wilson (2*n) (sqrt g)-(∫v in (0:ℝ)..g,unitaryLoop (2*n) v)/2 ∧
    symplectic n (sqrt g)=wilson (2*n) (sqrt g)+(∫v in (0:ℝ)..g,unitaryLoop (2*n) v)/2:=by
  rw [SO_measured N G,Sp_measured N G,U_measured _ G,←genuine_crosscap_integral N]
  have H:=true_sum N g
  constructor <;>linarith
#print axioms true_sum
#print axioms lagAdjacent_derivative
#print axioms actual_difference_derivative
#print axioms measured_even_odd
end AdS5CFT4.Localization.OrientifoldWilsonCrosscap
