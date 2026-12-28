import AdS5CFT4.Localization.WallCartan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! # Confluent Fourier source on the trace-free Cartan
The small Weyl-vector source is divided before taking a limit. The
oscillatory divided differences admit a global polynomial bound; the
complex nonoscillatory ones are used only in a finite determinant
at the external point. -/
open Real Finset Matrix MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WallRootLimit
open WallCartan WallHyper
def rootProd {n:ℕ}{R:Type*}[CommMonoid R](f:Fin n→Fin n→R):=∏i,∏j∈univ.filter (i<·),f i j
theorem product {n:ℕ}{R:Type*}[CommMonoid R](f g:Fin n→Fin n→R):
    rootProd (fun i j ↦f i j*g i j)=rootProd f*rootProd g:=by simp [rootProd,prod_mul_distrib]
theorem const {R:Type*}[CommMonoid R](c:R)(n:ℕ):rootProd (fun _ _:Fin n ↦c)=c^(n.choose 2):=by
  induction n with
  |zero=>simp [rootProd]
  |succ n ih=>
    have S (f:Fin (n+1)→Fin (n+1)→R):rootProd f=(∏j:Fin n,f 0 j.succ)*rootProd (fun i j:Fin n ↦f i.succ j.succ):=by
      unfold rootProd;rw [Fin.prod_univ_succ];simp only [prod_filter,Fin.prod_univ_succ,lt_irrefl,Fin.not_lt_zero,↓reduceIte,Fin.succ_pos,Fin.succ_lt_succ_iff,one_mul]
    rw [S,ih,Nat.choose_succ_succ,Nat.choose_one_right,pow_add];simp
def osc (k:ℂ)(v t:ℝ):=Complex.exp (k*(t:ℂ)*(v:ℂ))
def divdiff (k:ℂ)(v:ℝ)(t:ℝ):=dslope (osc k v) 0 t
theorem od (k:ℂ)(v t:ℝ):HasDerivAt (osc k v) (osc k v t*(k*(v:ℂ))) t:=by
  unfold osc;simpa using! (((hasDerivAt_id' t).ofReal_comp.const_mul k).mul_const (v:ℂ)).cexp
theorem dd0 (k:ℂ)(v:ℝ):divdiff k v 0=k*(v:ℂ):=by rw [divdiff,dslope_same,(od _ _ _).deriv];simp [osc]
theorem continuous_dd (k:ℂ)(v:ℝ):ContinuousAt (divdiff k v) 0:=continuousAt_dslope_same.mpr (od _ _ _).differentiableAt
theorem expand (k:ℂ)(v t:ℝ):osc k v t=1+(t:ℂ)*divdiff k v t:=by
  have H:=sub_smul_dslope (osc k v) 0 t;simp only [sub_zero,Complex.real_smul] at H
  have X:osc k v 0=1:=by simp [osc]
  rw [X] at H;unfold divdiff;linear_combination -H
def poly {n:ℕ}(x:C n):=rootProd (fun i j ↦(coord x j:ℂ)-(coord x i:ℂ))
def scaled {n:ℕ}(k:ℂ)(t:ℝ)(x:C n):=rootProd (fun i j ↦divdiff k (coord x j) t-divdiff k (coord x i) t)
theorem at_zero {n:ℕ}(k:ℂ)(x:C n):scaled k 0 x=k^(n.choose 2)*poly x:=by
  unfold scaled;simp_rw [dd0,←mul_sub];rw [product,const];rfl
theorem at_zero_cont {n:ℕ}(k:ℂ)(x:C n):ContinuousAt (fun t:ℝ ↦scaled k t x) 0:=by
  unfold scaled rootProd;apply tendsto_finsetProd;intro i _;apply tendsto_finsetProd;intro j _;exact (continuous_dd _ _).sub (continuous_dd _ _)
theorem vand {n:ℕ}(k:ℂ)(t:ℝ)(x:C n):
    (vandermonde (fun i ↦osc k (coord x i) t)).det=(t:ℂ)^(n.choose 2)*scaled k t x:=by
  rw [Matrix.det_vandermonde];simp_rw [←Finset.filter_lt_eq_Ioi]
  change rootProd (fun i j ↦osc k (coord x j) t-osc k (coord x i) t)=_
  have G(i j:Fin n):osc k (coord x j) t-osc k (coord x i) t=(t:ℂ)*(divdiff k (coord x j) t-divdiff k (coord x i) t):=by rw [expand k (coord x j) t,expand k (coord x i) t];ring
  simp_rw [G];rw [product,const];rfl
def iq:ℂ:=(q:ℂ)*Complex.I
theorem chord (t u v:ℝ):‖osc iq u t-osc iq v t‖≤|q*t*(u-v)|:=by
  have H:osc iq u t-osc iq v t=osc iq v t*(Complex.exp (Complex.I*((q*t*(u-v):ℝ):ℂ))-1):=by
    unfold osc iq;rw [mul_sub,mul_one,←Complex.exp_add];congr 2;push_cast;ring
  have V:‖osc iq v t‖=1:=by unfold osc iq;convert Complex.norm_exp_ofReal_mul_I (q*t*v) using 2;push_cast;ring
  rw [H,norm_mul,V,one_mul];exact Real.norm_exp_I_mul_ofReal_sub_one_le
theorem bound {n:ℕ}{t:ℝ}(T:t≠0)(x:C n):‖scaled iq t x‖≤(2*q*‖x‖)^(n.choose 2):=by
  rw [←const (2*q*‖x‖) n];unfold scaled rootProd;simp only [norm_prod]
  apply prod_le_prod₀ (fun _ _ ↦by positivity);intro i _
  apply prod_le_prod₀ (fun _ _ ↦norm_nonneg _);intro j _
  have G:=chord t (coord x j) (coord x i)
  have A:osc iq (coord x j) t-osc iq (coord x i) t=(t:ℂ)*(divdiff iq (coord x j) t-divdiff iq (coord x i) t):=by rw [expand iq (coord x j) t,expand iq (coord x i) t];ring
  rw [A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (show 0<q by unfold q;positivity)] at G
  have Q:‖divdiff iq (coord x j) t-divdiff iq (coord x i) t‖≤q*|coord x j-coord x i|:=
    (le_of_mul_le_mul_left (by simpa only [mul_assoc,mul_left_comm,mul_comm] using G) (abs_pos.mpr T))
  have H(l:Fin n):|coord x l|≤‖x‖:=by simpa [coord,Real.norm_eq_abs] using PiLp.norm_apply_le x.val l
  nlinarith only [Q,mul_le_mul_of_nonneg_left (abs_sub (coord x j) (coord x i)) (show 0≤q by unfold q;positivity),mul_le_mul_of_nonneg_left (H i) (show 0≤q by unfold q;positivity),mul_le_mul_of_nonneg_left (H j) (show 0≤q by unfold q;positivity)]
#print axioms at_zero
#print axioms bound
end AdS5CFT4.Localization.WallRootLimit
