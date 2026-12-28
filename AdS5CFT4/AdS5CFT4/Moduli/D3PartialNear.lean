import AdS5CFT4.Moduli.D3PartialWeighted
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! General centrifugal-wave crossover kernel. The ℓ-dependent
weight cancels the actual first derivative, uniformly K≤t/4 for every
ℓ≥0. This permits control all the way to the exact inversion radius;
fixed-radius outgoing data still need their own full-warp construction. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Partial
open Complex Real Set MeasureTheory Filter
open scoped Topology

def N(ℓ:ℕ):ℕ:=2*ℓ+4
def M(ℓ:ℕ):ℕ:=2*ℓ+3
lemma Nsucc(ℓ:ℕ):N ℓ=M ℓ+1:=by unfold N M;omega
lemma Mpos (ℓ:ℕ):0<M ℓ:=by unfold M;omega
lemma Nfour (ℓ:ℕ):4≤N ℓ:=by unfold N;omega

def potential(a t:ℝ):ℝ:=1+a^4/t^4
structure FullPair (ℓ:ℕ)(a:ℝ) where
  g : ℝ→ℂ
  v : ℝ→ℂ
  d : ∀t:ℝ,0<t→HasDerivAt g (v t) t
  dd : ∀t:ℝ,0<t→HasDerivAt v ((M ℓ:ℂ)/(t:ℂ)*v t-(potential a t:ℂ)*g t) t

def FullPair.free (ℓ:ℕ)(D:FreePair ℓ):FullPair ℓ 0 where
  g:=D.g
  v:=D.v
  d:=D.d
  dd:=fun t ht=>by simpa [M,potential] using D.dd t ht

def nearKernel(ℓ:ℕ)(x t:ℝ):ℝ:=(t-x^(N ℓ)/t^(M ℓ))/(N ℓ:ℝ)

theorem nearKernel_pos {ℓ:ℕ}{x t:ℝ}(xp:0<x)(xt:x≤t):
    0≤nearKernel ℓ x t ∧ nearKernel ℓ x t≤t/4:=by
  have tp:=xp.trans_le xt
  have E:x^(N ℓ)≤t^(N ℓ):=by gcongr
  have P:x^(N ℓ)/t^(M ℓ)≤t:=(div_le_iff₀ (pow_pos tp _)).mpr (by
    calc
      _≤t^(N ℓ):=E
      _=t*t^(M ℓ):=by rw [Nsucc,pow_succ];ring)
  have np:0<(N ℓ:ℝ):=by exact_mod_cast ((by decide:0<4).trans_le (Nfour ℓ))
  have nf:4≤(N ℓ:ℝ):=by exact_mod_cast Nfour ℓ
  unfold nearKernel
  constructor
  · exact div_nonneg (sub_nonneg.mpr P) np.le
  · apply (div_le_iff₀ np).mpr
    nlinarith [show 0≤x^(N ℓ)/t^(M ℓ) by positivity]

theorem nearKernel_jet (ℓ:ℕ)(x:ℝ){t:ℝ}(tp:0<t):
    HasDerivAt (nearKernel ℓ x) ((1+(M ℓ:ℝ)*x^(N ℓ)/t^(N ℓ))/(N ℓ:ℝ)) t:=by
  have P:=((hasDerivAt_id t).fun_sub ((hasDerivAt_const t (x^(N ℓ))).div
    ((hasDerivAt_id t).fun_pow (M ℓ)) (pow_ne_zero _ tp.ne'))).div_const (N ℓ:ℝ)
  apply P.congr_deriv
  have Z:t^(M ℓ)=t^(M ℓ-1)*t:=by
    conv_lhs=>rw [←Nat.sub_add_cancel (Mpos ℓ),pow_succ]
  rw [Nsucc,pow_succ]
  field_simp [tp.ne',pow_ne_zero _ tp.ne']
  simp only [id_eq,pow_succ]
  rw [Z]
  ring

theorem nearKernel_transport (ℓ:ℕ)(x:ℝ){t:ℝ}(tp:0<t):
    (1+(M ℓ:ℝ)*x^(N ℓ)/t^(N ℓ))/(N ℓ:ℝ)+(M ℓ:ℝ)/t*nearKernel ℓ x t=1:=by
  have mp:0<(M ℓ:ℝ)+1:=by positivity
  unfold nearKernel
  simp only [Nsucc,pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp [tp.ne',pow_ne_zero _ tp.ne',mp.ne']
  <;>ring

theorem true_near_integral {ℓ:ℕ}{a x:ℝ}(D:FullPair ℓ a)(xp:0<x)(xl:x≤1):
    D.g x=D.g 1-(nearKernel ℓ x 1:ℂ)*D.v 1-
      ∫t in x..1,(nearKernel ℓ x t:ℂ)*(potential a t:ℂ)*D.g t:=by
  let F(t:ℝ):ℂ:=D.g t-(nearKernel ℓ x t:ℂ)*D.v t
  have der(t:ℝ)(tp:0<t):
      HasDerivAt F ((nearKernel ℓ x t:ℂ)*(potential a t:ℂ)*D.g t) t:=by
    have Df:=(D.d t tp).fun_sub ((nearKernel_jet ℓ x tp).ofReal_comp.fun_mul (D.dd t tp))
    have E:(((1+(M ℓ:ℝ)*x^(N ℓ)/t^(N ℓ))/(N ℓ:ℝ):ℝ):ℂ)+
        (M ℓ:ℂ)/(t:ℂ)*(nearKernel ℓ x t:ℂ)=1:=by
      exact_mod_cast nearKernel_transport ℓ x tp
    apply Df.congr_deriv
    linear_combination -D.v t*E
  have cg:ContinuousOn D.g (uIcc x 1):=fun t ht=>(D.d t (xp.trans_le ((uIcc_of_le xl) ▸ ht).1)).continuousAt.continuousWithinAt
  have ck:ContinuousOn (fun t=>(nearKernel ℓ x t:ℂ)) (uIcc x 1):=
    fun t ht=>((nearKernel_jet ℓ x (xp.trans_le ((uIcc_of_le xl) ▸ ht).1)).ofReal_comp).continuousAt.continuousWithinAt
  have cv:ContinuousOn (fun t=>(potential a t:ℂ)) (uIcc x 1):=by
    intro t ht
    have tp:0<t:=xp.trans_le ((uIcc_of_le xl) ▸ ht).1
    apply ContinuousAt.continuousWithinAt
    unfold potential;fun_prop (disch:=positivity)
  have cf:ContinuousOn F (Icc x 1):=fun t ht=>(der t (xp.trans_le ht.1)).continuousAt.continuousWithinAt
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le xl cf
    (fun t ht=>der t (xp.trans ht.1)) ((ck.mul cv|>.mul cg).intervalIntegrable)
  have z:nearKernel ℓ x x=0:=by unfold nearKernel;rw [Nsucc,pow_succ];field_simp [xp.ne'] <;>ring
  rw [e];dsimp [F]
  rw [z,Complex.ofReal_zero,zero_mul,sub_zero]
  ring

#print axioms nearKernel_pos
#print axioms nearKernel_jet
#print axioms true_near_integral
end AdS5CFT4.Moduli.Absorb.Partial
