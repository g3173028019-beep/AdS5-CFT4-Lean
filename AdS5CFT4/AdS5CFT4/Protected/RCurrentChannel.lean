import AdS5CFT4.Protected.BFCriticalDictionary
import AdS5CFT4.Protected.StressTensorProjector
import AdS5CFT4.Protected.VectorScaleMellin
import AdS5CFT4.Protected.RCurrentNormalization
/-! # Fifteen R-current exchange generators and the unit-normalized four-point pole
The scalar pair has two R-indices. Acting with a unit rotation on its literal
two-point polarization gives the factor 2(Y₁·Y₂)(Y₁ᵏY₂ˡ−Y₁ˡY₂ᵏ).
Summing all 15 distinct plane generators yields 4(σ−τ), without a
representation-dimension substitute or a sum over 30 double-counted rotations. -/
noncomputable section
namespace AdS5CFT4.Protected.StressWick
open Finset Witten Witten.VectorScale Witten.RCurrent Witten.BFExchange
open Witten.Contact.Four.Mellin
def omega (k l:Fin 6) (v:Y):Y:=fun i=>(if i=k then v l else 0)-(if i=l then v k else 0)
def antisym (k l:Fin 6) (a b:Y):=a k*b l-a l*b k
def chargeVertex (k l:Fin 6) (a b:Y):=2*pol a b*pol a (omega k l b)
def rSum (a b c e:Y):=∑ k:Fin 6,∑ l:Fin 6,if k<l then chargeVertex k l a b*chargeVertex k l c e else 0

lemma charge_vertex (k l:Fin 6) (a b:Y):chargeVertex k l a b=2*pol a b*antisym k l a b:=by
  have H:pol a (omega k l b)=antisym k l a b:=by
    unfold pol omega antisym;simp_rw [mul_sub,Finset.sum_sub_distrib,mul_ite];simp
  rw [chargeVertex,H]
theorem fifteen : (Finset.univ.filter (fun p:Fin 6×Fin 6=>p.1<p.2)).card=15:=by decide

private lemma full_pair (a b c e:Y):
    (∑ k:Fin 6,∑ l:Fin 6,antisym k l a b*antisym k l c e)=
      2*(pol a c*pol b e-pol a e*pol b c):=by
  have E (k l:Fin 6):antisym k l a b*antisym k l c e=
      (a k*c k)*(b l*e l)-(a k*e k)*(b l*c l)-(b k*c k)*(a l*e l)+(b k*e k)*(a l*c l):=by unfold antisym;ring
  simp_rw [E,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul];unfold pol;ring

private lemma halves (f:Fin 6→Fin 6→ℂ) (d:∀ i,f i i=0) (s:∀ i j,f i j=f j i):
    (∑ i:Fin 6,∑ j:Fin 6,f i j)=2*∑ i:Fin 6,∑ j:Fin 6,if i<j then f i j else 0:=by
  have E (i j:Fin 6):f i j=(if i<j then f i j else 0)+(if j < i then f j i else 0):=by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,(not_lt_of_ge h.le)]
    · subst j;simp [d]
    · simp [h,not_lt_of_ge h.le,s i j]
  calc _=∑ i:Fin 6,∑ j:Fin 6,((if i<j then f i j else 0)+(if j < i then f j i else 0)):=by
          apply Finset.sum_congr rfl;intro i _;exact Finset.sum_congr rfl (fun j _=>E i j)
       _=_:=by simp_rw [Finset.sum_add_distrib];rw [Finset.sum_comm (f:=fun i j:Fin 6=>if j < i then f j i else 0)];ring

theorem actual_R_tensor (a b c e:Y) (h:pol a b*pol c e≠0):
    rSum a b c e/(pol a b*pol c e)^2=4*(sigma a b c e-tau a b c e):=by
  let f:=fun k l:Fin 6=>antisym k l a b*antisym k l c e
  have H:=halves f (fun i=>by simp [f,antisym]) (fun i j=>by unfold f antisym;ring)
  have P:=full_pair a b c e
  change (∑ k,∑ l,f k l)=_ at P
  let S:=∑ k:Fin 6,∑ l:Fin 6,if k<l then f k l else 0
  have H2:S=pol a c*pol b e-pol a e*pol b c:=by change _=2*S at H;linear_combination (P-H)/2
  have E (k l:Fin 6):(if k<l then chargeVertex k l a b*chargeVertex k l c e else 0)=
     (4*pol a b*pol c e)*(if k<l then f k l else 0):=by by_cases q:k<l <;> simp [q,charge_vertex,f] <;> ring
  unfold rSum;simp_rw [E,←Finset.mul_sum];change ((4*pol a b*pol c e)*S)/_=_
  rw [H2,sigma,tau];field_simp [left_ne_zero_of_mul h,right_ne_zero_of_mul h] <;> ring

/-- The amplitude compared here is solely the chosen unit-gauge Maxwell
exchange diagram. Scalar and graviton diagrams, contact terms, and the
interacting-theory protection statement are separate. -/
theorem normalized_spin {n:ℕ} (hn:0<n) {κ:ℝ} (hκ:0<κ) (cal:(6/Real.pi^2)/κ=freeCJ n)
    (a b c e:Y) (h:pol a b*pol c e≠0) (z:Strip) (hs:1<z.s):
    ((κ*BF.normC^2*spinPole z:ℝ):ℂ)*(rSum a b c e/(pol a b*pol c e)^2)=
       (4/(n:ℂ))*(sigma a b c e-tau a b c e)*((z.t-z.k:ℝ):ℂ)/((z.s-1:ℝ):ℂ):=by
  rw [(kinetic_calibration hn hκ).mp cal,actual_R_tensor _ _ _ _ h];unfold spinPole barePole BF.normC
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have N:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
  have S:((z.s:ℂ)-1)≠0:=by exact_mod_cast (show z.s-1≠0 by linarith)
  push_cast;field_simp [P,N,S] <;> ring
end AdS5CFT4.Protected.StressWick
#print axioms AdS5CFT4.Protected.StressWick.actual_R_tensor
#print axioms AdS5CFT4.Protected.StressWick.normalized_spin
