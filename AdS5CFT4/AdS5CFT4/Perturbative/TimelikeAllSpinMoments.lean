import AdS5CFT4.SUSY.CollinearTimelikeMoments
import AdS5CFT4.Perturbative.TwistTwoEulerRows
/-! All physical integer Mellin spins J=n+2 of the actual leading
timelike N=4 splitting channels. Reuse the measured degree-resolved
occupied/hole daughter probabilities and energy-fixed virtual
subtraction from CollinearTimelikeMoments. The real/virtual endpoint
cancellation is a true polynomial identity for every n, not just
the known J=3 moment. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TimelikeAll
open Real Set MeasureTheory Finset Matrix
open AdS5CFT4.SUSY.Timelike
open AdS5CFT4.Perturbative.TwistTwo (H pos)

def baseCoeff(k c:Fin 3):Fin 4→ℝ :=
  !![![0,-4,2,-2],![0,4,-8,8],![0,0,6,-6];
     ![2,-2,1,0],![-2,2,-4,0],![0,0,3,0];
     ![2,-2,0,0],![0,4,0,0],![-2,-2,0,0]] k c

def baseReg(k c:Fin 3)(x:ℝ):ℝ:=∑ j:Fin 4,baseCoeff k c j*x^j.val
theorem base_cancellation(k c:Fin 3)(x:ℝ):
    (1-x)*baseReg k c x=channel k c x-virtual k c:=by
  rw [all_channels]
  fin_cases k <;> fin_cases c <;>
    norm_num [baseReg,baseCoeff,realKernel,virtual,Fin.sum_univ_succ] <;>ring

def geom(n:ℕ)(x:ℝ):ℝ:=∑ r∈range n,x^r
theorem geom_cancel(n:ℕ)(x:ℝ):(1-x)*geom n x=1-x^n:=by
  induction n with
  | zero=>simp [geom]
  | succ n ih=>
    rw [geom,sum_range_succ,show (∑ r∈range n,x^r)=geom n x by rfl,mul_add,ih,pow_succ]
    ring

def reg(n:ℕ)(k c:Fin 3)(x:ℝ):ℝ:=
  x^n*baseReg k c x-virtual k c*geom n x
def literal(n:ℕ)(k c:Fin 3)(x:ℝ):ℝ:=
  (x^(n+1)*channel k c x-x*virtual k c)/(x*(1-x))

theorem all_cancellation(n:ℕ)(k c:Fin 3)(x:ℝ):
    (1-x)*reg n k c x=x^n*channel k c x-virtual k c:=by
  unfold reg
  rw [mul_sub,show (1-x)*(x^n*baseReg k c x)=x^n*((1-x)*baseReg k c x) by ring,
    show (1-x)*(virtual k c*geom n x)=virtual k c*((1-x)*geom n x) by ring,
    base_cancellation,geom_cancel]
  ring

theorem actual_pointwise(n:ℕ)(k c:Fin 3){x:ℝ}(h:0<x)(h1:x<1):
    literal n k c x=reg n k c x:=by
  unfold literal
  rw [div_eq_iff (mul_ne_zero h.ne' (sub_pos.mpr h1).ne')]
  rw [pow_succ]
  linear_combination -x*all_cancellation n k c x

theorem reg_continuous(n:ℕ)(k c:Fin 3):Continuous (reg n k c):=by
  unfold reg baseReg geom
  fun_prop

theorem actual_integrable(n:ℕ)(k c:Fin 3):
    IntegrableOn (literal n k c) (Ioo (0:ℝ) 1):=by
  have A:IntegrableOn (reg n k c) (Icc (0:ℝ) 1):=
    (reg_continuous n k c).continuousOn.integrableOn_Icc
  apply (A.mono_set Ioo_subset_Icc_self).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (actual_pointwise n k c hx.1 hx.2).symm

def baseMoment(n:ℕ)(k c:Fin 3):ℝ :=
  let y:ℝ:=n
  !![-4/(y+2)+2/(y+3)-2/(y+4),4/(y+2)-8/(y+3)+8/(y+4),6/(y+3)-6/(y+4);
     2/(y+1)-2/(y+2)+1/(y+3),-2/(y+1)+2/(y+2)-4/(y+3),3/(y+3);
     2/(y+1)-2/(y+2),4/(y+2),-2/(y+1)-2/(y+2)] k c

theorem weighted_base(n:ℕ)(k c:Fin 3):
    (∫x in (0:ℝ)..1,x^n*baseReg k c x)=baseMoment n k c:=by
  have F(x:ℝ):x^n*baseReg k c x=
      ∑ j:Fin 4,baseCoeff k c j*x^(n+j.val):=by
    unfold baseReg
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro j _
    rw [pow_add]
    ring
  simp_rw [F]
  rw [intervalIntegral.integral_finsetSum (fun j _=>(by fun_prop:Continuous
      (fun x:ℝ=>baseCoeff k c j*x^(n+j.val))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,integral_pow]
  fin_cases k <;>fin_cases c <;>
    norm_num [baseCoeff,baseMoment,Fin.sum_univ_succ,Nat.cast_add] <;>ring

theorem geom_moment(n:ℕ):(∫x in (0:ℝ)..1,geom n x)=H n:=by
  unfold geom H pos
  rw [intervalIntegral.integral_finsetSum (fun r _=>(continuous_pow r).intervalIntegrable _ _)]
  simp_rw [integral_pow]
  simp

def momentMatrix(n:ℕ):Matrix (Fin 3) (Fin 3) ℝ :=
  fun k c=>∫x in Ioo (0:ℝ) 1,literal n k c x
def shiftMatrix(n:ℕ):Matrix (Fin 3) (Fin 3) ℝ:=fun k c=>baseMoment n k c

theorem actual_all_moments(n:ℕ):
    momentMatrix n=shiftMatrix n-(2*H n) • (1:Matrix (Fin 3) (Fin 3) ℝ):=by
  ext k c
  unfold momentMatrix
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx=>actual_pointwise n k c hx.1 hx.2),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  unfold reg
  rw [intervalIntegral.integral_sub
    ((by unfold baseReg;fun_prop : Continuous (fun x:ℝ=>x^n*baseReg k c x)).intervalIntegrable _ _)
    ((by unfold geom;fun_prop : Continuous (fun x:ℝ=>virtual k c*geom n x)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,weighted_base,geom_moment,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  unfold virtual shiftMatrix
  split_ifs <;> ring

end AdS5CFT4.Perturbative.TimelikeAll
#print axioms AdS5CFT4.Perturbative.TimelikeAll.actual_integrable
#print axioms AdS5CFT4.Perturbative.TimelikeAll.actual_all_moments
