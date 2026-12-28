import AdS5CFT4.Perturbative.QSCHahnExplicitTwoLoop
/-! Closed harmonic weights and exact spectral endpoint jets
of the independently derived NLO polynomial. The reflected
B choice has a different homogeneous term from source Eq.(3.14)
before top-degree removal; the final unique Q^(1) is unchanged.
The finite binomial-weighted sums are the literal parameter
and rapidity derivatives, not a fitted anomalous dimension. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial Finset

def Hc(n:ℕ):ℂ:=∑ k∈range n,1/((k:ℂ)+1)
def Hc2(n:ℕ):ℂ:=∑ k∈range n,1/((k:ℂ)+1)^2

theorem Hc_harmonic(n:ℕ):Hc n=(harmonic n:ℂ):=by
  simp [Hc,harmonic,one_div,Rat.cast_sum,Rat.cast_inv,Nat.cast_add]

theorem Hc_succ(n:ℕ):Hc (n+1)=Hc n+1/((n:ℂ)+1):=by
  simp only [Hc,sum_range_succ]

theorem weightA(S n:ℕ):
    weightJet 1 0 S n=2*(Hc (S+n)-Hc S)-Hc n:=by
  have E:=sum_range_add (fun k:ℕ=>(1:ℂ)/((k:ℂ)+1)) S n
  unfold weightJet Hc
  rw [E]
  simp only [Nat.cast_add,mul_one,zero_mul,zero_div,add_zero,sum_sub_distrib,div_eq_mul_inv,one_mul]
  ring_nf
  rw [←Finset.sum_mul]
  ring

theorem weightB(S n:ℕ):weightJet 0 1 S n=Hc2 n:=by
  simp [weightJet,Hc2]

theorem halfGamma_Hc(S:ℕ):halfGamma S=4*Hc S:=by
  rw [halfGamma,←actual_gauge_harmonic,Hc_harmonic]
  push_cast
  ring

theorem closed_normalization(M:ℕ):
    topNorm M=4*(Hc2 (2*M)+Hc (2*M)*(3*Hc (2*M)-2*Hc (4*M))):=by
  unfold topNorm
  rw [weightA,weightB,halfGamma_Hc,show 2*M+2*M=4*M by omega]
  ring

theorem rising_derivative_one(n:ℕ):
    (risingPoly n).derivative.eval 1=(n.factorial:ℂ)*Hc n:=by
  induction n with
  | zero=>simp [risingPoly,Hc]
  | succ n ih=>
    rw [risingPoly,derivative_mul]
    simp only [eval_add,eval_mul,eval_X,eval_C,eval_one,
      derivative_add,derivative_X,derivative_C,add_zero,ih,rising_eval,rising_one,
      mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Hc_succ]
    have N:((n:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero n
    field_simp [N]
    ring

theorem jet_zero(d e:ℂ)(S:ℕ):(jetPoly d e S).eval 0=0:=by
  rw [jet_eval,deformJet,sum_range_succ']
  simp [weightJet,rising_zero]

theorem jet_one(d e:ℂ)(S:ℕ):(jetPoly d e S).eval 1=
    ∑ n∈range (S+1),TwistThreeWilson.signedBin S n*weightJet d e S n:=by
  rw [jet_eval]
  unfold deformJet
  apply sum_congr rfl
  intro n hn
  rw [rising_one,show coefficient S n*weightJet d e S n*(n.factorial:ℂ)=
    (coefficient S n*(n.factorial:ℂ))*weightJet d e S n by ring,
    weighted S n (Nat.le_of_lt_succ (mem_range.mp hn))]

theorem jet_derivative_one(d e:ℂ)(S:ℕ):(jetPoly d e S).derivative.eval 1=
    ∑ n∈range (S+1),TwistThreeWilson.signedBin S n*weightJet d e S n*Hc n:=by
  simp only [jetPoly,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,
    rising_derivative_one]
  apply sum_congr rfl;intro n hn
  rw [←weighted S n (Nat.le_of_lt_succ (mem_range.mp hn))]
  ring

theorem jet_derivative_zero(d e:ℂ)(S:ℕ):(jetPoly d e S).derivative.eval 0=
    ∑ n∈range S,TwistThreeWilson.signedBin S (n+1)*weightJet d e S (n+1)/((n:ℂ)+1):=by
  rw [jetPoly,derivative_sum,eval_finsetSum,sum_range_succ']
  simp only [derivative_C_mul,eval_mul,eval_C,rising_derivative,weightJet]
  simp only [risingPoly,derivative_one,eval_zero,mul_zero,add_zero]
  apply sum_congr rfl;intro n hn
  have W:=derivative_weight S n (Nat.succ_le_of_lt (mem_range.mp hn))
  rw [show coefficient S (n+1)*(∑ k∈range (n+1),_) * (n.factorial:ℂ)=
    (coefficient S (n+1)*(n.factorial:ℂ))*
      (∑ k∈range (n+1),(2*d/((S:ℂ)+k+1)-d/((k:ℂ)+1)+e/((k:ℂ)+1)^2)) by ring,W]
  ring

-- The original normalization is removed by the logarithmic
-- derivative combination g'(0)-g(0) f'(0).
theorem actual_mix_endpoint(M:ℕ)(h:0<M):
    (nloPoly M).derivative.eval 0-(nloPoly M).eval 0*(fPoly (2*M)).derivative.eval 0=
      halfGamma (2*M)*(jetPoly 1 0 (2*M)).derivative.eval 0-
        2*(jetPoly 0 1 (2*M)).derivative.eval 0+
        2*(jetPoly 0 1 (2*M)).derivative.eval 1-
        4*Hc (2*M)*(jetPoly 0 1 (2*M)).eval 1:=by
  rw [←actual_explicit_NLO h]
  unfold explicitNLO deformationRaw
  simp only [derivative_add,derivative_sub,derivative_C_mul,eval_add,eval_sub,
    eval_mul,eval_C,eval_comp,eval_X,sub_zero,jet_zero,mul_zero,zero_sub,
    derivative_comp,derivative_C,derivative_X,eval_one]
  rw [f_eval,f_zero,f_derivative_zero,Hc_harmonic]
  simp
  ring

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.closed_normalization
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.jet_derivative_zero
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_mix_endpoint
