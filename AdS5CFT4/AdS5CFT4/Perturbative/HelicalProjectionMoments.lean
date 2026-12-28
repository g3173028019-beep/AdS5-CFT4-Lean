import AdS5CFT4.Perturbative.HelicalFixedChargeCurve
import AdS5CFT4.Perturbative.HelicalSpectralDictionary
import Mathlib.Algebra.Polynomial.Derivative
/-! # Central occupation: exact signed sampling moments, no saddle postulate
The coefficient of (1−y)^j(1+y)^(L−j) measures a product of j distinct
occupation signs on the half-filled binary slice. It is at most the mass
binom(L,L/2); every fixed nonempty moment tends to zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer.Projection
open Polynomial Filter Finset Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def bin (j l:ℕ):Polynomial ℝ:=(1-X)^j*(1+X)^l
theorem unit (j l:ℕ):(bin j l).coeff 0=1:=by simp [bin,coeff_zero_eq_eval_zero]
theorem add_sign (j l m:ℕ):(bin (j+1) l).coeff (m+1)=(bin j l).coeff (m+1)-(bin j l).coeff m:=by
  rw [show bin (j+1) l=(1-X)*bin j l by unfold bin;rw [pow_succ'];ring,sub_mul,one_mul,coeff_sub,coeff_X_mul]
theorem dominated (j l m:ℕ):|(bin j l).coeff m|≤((j+l).choose m:ℝ):=by
  induction j generalizing m with
  | zero=>simp [bin,coeff_one_add_X_pow]
  | succ j I=>cases m with
    | zero=>simp [unit]
    | succ m=>
      rw [add_sign,show j+1+l=(j+l)+1 by omega,Nat.choose_succ_succ,Nat.cast_add]
      exact (abs_sub _ _).trans (by linarith [I (m+1),I m])
theorem euler (p:Polynomial ℝ) (k:ℕ):(X*derivative p).coeff k=k*p.coeff k:=by
  cases k with
  | zero=>simp
  | succ k=>rw [coeff_X_mul,coeff_derivative];push_cast;ring
theorem dp (l:ℕ):derivative ((1+X:Polynomial ℝ)^(l+1))=((l:Polynomial ℝ)+1)*(1+X)^l:=by
  rw [derivative_pow];simp
theorem dm (l:ℕ):derivative ((1-X:Polynomial ℝ)^(l+1))= -(((l:Polynomial ℝ)+1)*(1-X)^l):=by
  rw [derivative_pow];simp
theorem recurrence_poly (j l:ℕ):
    C ((l:ℝ)+1)*bin (j+2) l+C ((j:ℝ)+1)*bin j (l+2)=
    C ((j:ℝ)+l+2)*bin (j+1) (l+1)-C 2*(X*derivative (bin (j+1) (l+1))):=by
  simp only [bin,derivative_mul,dp,dm]
  simp [pow_succ,show C (2:ℝ)=(2:Polynomial ℝ) from map_ofNat C 2];ring
theorem initial_poly (l:ℕ):
    C ((l:ℝ)+1)*bin 1 l=C ((l:ℝ)+1)*bin 0 (l+1)-C 2*(X*derivative (bin 0 (l+1))):=by
  simp only [bin,pow_zero,one_mul,dp,pow_one]
  simp [pow_succ,show C (2:ℝ)=(2:Polynomial ℝ) from map_ofNat C 2];ring
def length (h:ℕ):ℕ:=2*(h+1)
def mass (h:ℕ):ℝ:=((length h).choose (h+1):ℕ)
def mom (h j:ℕ):ℝ:=(bin j (length h-j)).coeff (h+1)/mass h
theorem mass_pos (h:ℕ):0<mass h:=by unfold mass;exact_mod_cast Nat.choose_pos (show h+1≤length h by unfold length;omega)
theorem zero (h:ℕ):mom h 0=1:=by simp [mom,bin,coeff_one_add_X_pow,mass,(mass_pos h).ne',Nat.choose_ne_zero (show h+1≤length h by unfold length;omega)]
theorem abs_bound (h j:ℕ) (J:j≤length h):|mom h j|≤1:=by
  rw [mom,abs_div,abs_of_nonneg (mass_pos h).le,div_le_one (mass_pos h)]
  simpa [mass,show j+(length h-j)=length h by omega] using dominated j (length h-j) (h+1)
theorem one (h:ℕ):mom h 1=0:=by
  let l:=length h-1;have L:l+1=length h:=by dsimp [l,length];omega
  have Q:=congrArg (fun p:Polynomial ℝ=>p.coeff (h+1)) (initial_poly l)
  simp only [coeff_C_mul,coeff_sub,euler] at Q
  have N:(l:ℝ)+1=2*((h:ℝ)+1):=by exact_mod_cast L
  have A: 0 < (l:ℝ)+1:=by positivity
  change (bin 1 l).coeff (h+1)/mass h=0
  apply div_eq_zero_iff.mpr;left
  apply (mul_eq_zero.mp (show ((l:ℝ)+1)*(bin 1 l).coeff (h+1)=0 by rw [Q,N];push_cast;ring)).resolve_left A.ne'
theorem step (h j:ℕ) (J:j+2≤length h):
    ((length h:ℝ)-(j+1))*mom h (j+2)= -((j:ℝ)+1)*mom h j:=by
  let l:=length h-(j+2)
  have M:j+l+2=length h:=by unfold l;omega
  have L:(l:ℝ)+1=(length h:ℝ)-(j+1):=by apply eq_sub_of_add_eq;exact_mod_cast (show l+1+(j+1)=length h by omega)
  have Q:=congrArg (fun p:Polynomial ℝ=>p.coeff (h+1)) (recurrence_poly j l)
  simp only [coeff_add,coeff_C_mul,coeff_sub,euler] at Q
  have T:(j:ℝ)+l+2=2*((h:ℝ)+1):=by exact_mod_cast M
  have A:((l:ℝ)+1)*(bin (j+2) l).coeff (h+1)= -((j:ℝ)+1)*(bin j (l+2)).coeff (h+1):=by
    rw [T] at Q;push_cast at Q;linear_combination Q
  unfold mom;rw [←L,show length h-j=l+2 by omega];unfold l at A;linear_combination A/mass h
theorem vanishes (j:ℕ) :Tendsto (fun h=>mom h (j+1)) atTop (𝓝 0):=by
  cases j with
  | zero=>simp only [zero_add,one];exact tendsto_const_nhds
  | succ j=>
    have E:Tendsto (fun h:ℕ=>(length h:ℝ)-((j:ℝ)+1)) atTop atTop:=by
      have L:Tendsto length atTop atTop:=tendsto_atTop.mpr (fun b=>by filter_upwards [eventually_ge_atTop b] with n N;unfold length;omega)
      simpa [Function.comp_def,sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-((j:ℝ)+1)) ((show Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).comp L)
    apply squeeze_zero_norm' (a:=fun h:ℕ=>((j:ℝ)+1)/((length h:ℝ)-(j+1))) _ (tendsto_const_nhds.div_atTop E)
    filter_upwards [eventually_ge_atTop (j+2)] with h H
    have J:j+2≤length h:=by unfold length;omega
    have P:(0:ℝ)<(length h:ℝ)-(j+1):=by apply sub_pos.mpr;exact_mod_cast (show j+1<length h by omega)
    apply (le_div_iff₀ P).mpr
    have B:=congrArg abs (step h j J)
    simp only [abs_mul,abs_neg,abs_of_pos P,abs_of_nonneg (show 0≤(j:ℝ)+1 by positivity)] at B
    rw [Real.norm_eq_abs,mul_comm,B];nlinarith [abs_bound h j (by omega)]
end AdS5CFT4.Perturbative.HelicalTransfer.Projection
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.Projection.vanishes
