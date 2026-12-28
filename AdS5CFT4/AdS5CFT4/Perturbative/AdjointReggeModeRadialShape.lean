import AdS5CFT4.Perturbative.AdjointReggeModeShape
import AdS5CFT4.Perturbative.AdjointReggeZeroMellin

/-! Resolve the finite same-sign partition and opposite-sign tower
at nonzero azimuthal spin n=k+1. The harmonic-number coefficient
is derived from the finite pair decomposition, not set by the
known BFKL spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real MeasureTheory Finset

def signK(k:ℕ):ℝ:=(-1)^(k+1)
def harmonicK(k:ℕ):ℝ:=∑ m∈range k,1/freq m
def pairFin(k:ℕ):ℝ:=∑ m∈range k,1/(freq m*((k:ℝ)-m))

theorem true_harmonic_pair(k:ℕ):pairFin k=2*harmonicK k/freq k:=by
  have E(m:ℕ)(M:m∈range k):1/(freq m*((k:ℝ)-m))=
      (1/freq m+1/freq (k-1-m))/freq k:=by
    have L:=mem_range.mp M
    have A:((k-1-m:ℕ):ℝ)+1=(k:ℝ)-m:=by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast;ring
    have P:0<(k:ℝ)-m:=sub_pos.mpr (by exact_mod_cast L)
    unfold freq
    rw [A]
    field_simp [P.ne',show (m:ℝ)+1≠0 by positivity,show (k:ℝ)+1≠0 by positivity]
    <;>ring
  unfold pairFin harmonicK
  rw [sum_congr rfl E,←sum_div,sum_add_distrib,sum_range_reflect (fun m=>1/freq m) k]
  ring

theorem sign_shift {k:ℕ}(K:0<k):(-1:ℝ)^(k-1)=signK k :=by
  unfold signK
  have E:k+1=(k-1)+2:=by omega
  rw [E,pow_add];norm_num

theorem finite_coeff(r:ℝ){k m:ℕ}(M:m<k):
    coeff r m*coeff r (k-1-m)= signK k*r^(k+1)/(freq m*((k:ℝ)-m)):=by
  have A:m+(k-1-m)=k-1:=by omega
  have B:m+1+(k-1-m+1)=k+1:=by omega
  have C₁:((k-1-m:ℕ):ℝ)+1=(k:ℝ)-m:=by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast;ring
  unfold coeff freq
  rw [div_mul_div_comm,mul_mul_mul_comm,←pow_add,←pow_add,A,B,sign_shift (by omega),C₁]

theorem actual_finite_shape(r:ℝ)(k:ℕ):
    finitePart r k=signK k*r^(k+1)*(2*harmonicK k/freq k):=by
  rw [←true_harmonic_pair]
  unfold finitePart pairFin
  rw [mul_sum]
  apply sum_congr rfl
  intro m M
  rw [finite_coeff r (mem_range.mp M)]
  ring

theorem actual_tail_shape(r:ℝ)(k m:ℕ):
    tail r (k+1) m=signK k*r^(2*m+k+3)/(freq m*(freq m+freq k)):=by
  unfold tail coeff freq signK
  have A:m+(m+(k+1))=k+1+2*m:=by omega
  have B:m+1+(m+(k+1)+1)=2*m+k+3:=by omega
  rw [div_mul_div_comm,mul_mul_mul_comm,←pow_add,←pow_add,A,B,pow_add,pow_mul]
  norm_num
  push_cast;ring

theorem actual_linear_shape(r:ℝ)(k:ℕ):
    coeff r k= -signK k*r^(k+1)/freq k:=by
  unfold coeff signK freq
  rw [pow_succ (-1:ℝ) k];ring

def decayTerm(k m:ℕ)(x:ℝ):ℝ:=
    exp (-(2*freq m+freq k)*x)/(freq m*(freq m+freq k))
def bracketProfile(k:ℕ)(x:ℝ):ℝ:=
    (2*harmonicK k/freq k)*exp (-freq k*x)+2*(∑'m,decayTerm k m x)
      -(2*x/freq k)*exp (-freq k*x)

theorem true_tail_decay(k m:ℕ)(x:ℝ):
    tail (exp (-x)) (k+1) m=signK k*decayTerm k m x:=by
  rw [actual_tail_shape]
  unfold decayTerm
  rw [←Real.exp_natCast_mul]
  unfold freq
  push_cast
  rw [show (2*(m:ℝ)+(k:ℝ)+3)*(-x)= -(2*((m:ℝ)+1)+((k:ℝ)+1))*x by ring]
  ring

theorem actual_shape {x:ℝ}(X:0<x)(k:ℕ):
    avg (fun θ=>cw (k+1) θ*logProduct x θ)=signK k*bracketProfile k x:=by
  rw [actual_product_mode X,actual_finite_shape,actual_linear_shape]
  simp_rw [true_tail_decay,tsum_mul_left]
  unfold bracketProfile freq
  rw [←Real.exp_natCast_mul]
  push_cast;ring_nf

#print axioms true_harmonic_pair
#print axioms actual_shape
end AdS5CFT4.Perturbative.AdjointRegge
