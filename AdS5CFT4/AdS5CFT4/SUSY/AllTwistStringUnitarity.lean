import AdS5CFT4.SUSY.TwistSixStringMixing

/-! # The scalar string-loop charge sums at every twist, including mixing
Carry out the full finite sum in the source 22pp projections (Alday,
arXiv:1812.11783, Eqs. 47–50), with the flat-space κ(p)=(p+1)₃.
All actual channels 2≤p≤n+2 are retained; p=0,1 vanish as stated.
Equations (47),(48) are general tree input, NOT derived here at every
charge from bulk vertices. At n=0,1 the separate true Mellin/4d-OPE
construction checks the resulting normalizations independently. -/
open Finset
noncomputable section
namespace AdS5CFT4.SUSY.StringTowers

def κ (p:ℝ):=(p+1)*(p+2)*(p+3)
def k5 (n:ℝ):=(n+1)*(n+2)*(n+3)*(n+4)*(n+5)
def k3 (n:ℝ):=(n+2)*(n+3)*(n+4)
def single (n p:ℝ):=κ p*(k5 n)^2*k3 n*(p-1)*p^2*(n-p+3)/(24*(2*n+5)*(2*n+7)*(p+2)*(p+3))
def square (n p:ℝ):=(κ p)^2*(k5 n)^3*k3 n*(n+3)^2*(p-1)*p^2*(n-p+3)*(n+p+3)/
    (48*(2*n+5)^2*(2*n+7)^2*(p+1)*(p+2)^2*(p+3)^2)
def s₁ (n:ℝ):=(n+1)^3*(n+2)^4*(n+3)^5*(n+4)^4*(n+5)^3/(720*(2*n+5)*(2*n+7))
def s₂ (n:ℝ):=(n+1)^4*(n+2)^5*(n+3)^7*(n+4)^5*(n+5)^4/(3360*(2*n+5)*(2*n+7))

def t₁ (m p:ℝ):=p^2*(p^2-1)*(m-p)
def t₂ (m p:ℝ):=p^2*(p^2-1)*(m^2-p^2)
def prim₁ (m k:ℝ):= -k*(k-2)*(k-1)*(k+1)*(5*k^2-6*k*m-5*k+3*m)/30
def prim₂ (m k:ℝ):= -k*(k-2)*(k-1)*(k+1)*(2*k-1)*(5*k^2-5*k-7*m^2-2)/70
def amp₁ (n:ℝ):=(k5 n)^2*k3 n/(24*(2*n+5)*(2*n+7))
def amp₂ (n:ℝ):=(k5 n)^3*k3 n*(n+3)^2/(48*(2*n+5)^2*(2*n+7)^2)

theorem kernel (n p:ℕ):
    single n p=amp₁ n*t₁ (n+3) p ∧ square n p=amp₂ n*t₂ (n+3) p:=by
  unfold single square amp₁ amp₂ t₁ t₂ κ;constructor <;>field_simp <;>ring

theorem primitives (m:ℝ)(k:ℕ):
    ∑p∈range k,t₁ m p=prim₁ m k ∧ ∑p∈range k,t₂ m p=prim₂ m k:=by
  induction k with
  | zero=>norm_num [prim₁,prim₂]
  | succ k ih=>rw [sum_range_succ,sum_range_succ,ih.1,ih.2];unfold prim₁ prim₂ t₁ t₂;push_cast;constructor <;>ring

/-- All n, not an interpolation of the two measured twists. The dynamic
input is exactly the specified first-order charge-resolved projection. -/
theorem all_charges (n:ℕ):
    ∑p∈range (n+3),single n p=s₁ n ∧ ∑p∈range (n+3),square n p=s₂ n:=by
  simp_rw [(kernel n _).1,(kernel n _).2,←mul_sum]
  rw [(primitives ((n:ℝ)+3) (n+3)).1,(primitives ((n:ℝ)+3) (n+3)).2]
  unfold prim₁ prim₂ amp₁ amp₂ k3 k5 s₁ s₂;push_cast;constructor <;>field_simp <;>ring

/-- Independent measured primary orders at n=0 and 1: 2222 unit GFF
weights 1/10 and 2/175; 1/8 from the exponential Taylor coefficient. -/
theorem first_two:
    (1/10:ℝ)*s₁ 0/8=432/7 ∧ (1/10:ℝ)*s₂ 0/8=233280/49 ∧
    (2/175:ℝ)*s₁ 1/8=138240/49 ∧ (2/175:ℝ)*s₂ 1/8=597196800/343:=by
  norm_num [s₁,s₂]

#print axioms all_charges
#print axioms first_two
end AdS5CFT4.SUSY.StringTowers
