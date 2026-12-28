import AdS5CFT4.Moduli.D3ShellShearRoundChart
/-! The actual normal stereographic S5 chart gives the same selected
flat-worldvolume Ricci row as the reduced radial calculation.
All angular connection derivatives potentially entering this row
vanish identically before evaluating the chart center; the other
original connection products and base derivatives are matched there. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Shear
open Real Finset Matrix
open scoped Matrix BigOperators

def fullConn(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(p:Point5)(k i j:Ix):ℝ:=
  ∑l:Ix,fullInv A F t r p k l/2*
    (fullD i (fun t r p=>fullMetric A F t r p l j) t r p+
     fullD j (fun t r p=>fullMetric A F t r p l i) t r p-
     fullD l (fun t r p=>fullMetric A F t r p i j) t r p)

theorem original_full_conn_pick(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(p:Point5)(k i j:Ix):
    fullConn A F t r p k i j=(fullDiag A F t r p k)⁻¹/2*
    (fullD i (fun t r p=>fullMetric A F t r p k j) t r p+
     fullD j (fun t r p=>fullMetric A F t r p k i) t r p-
     fullD k (fun t r p=>fullMetric A F t r p i j) t r p):=by
  unfold fullConn fullInv
  cases k <;>simp [ite_div,ite_mul]

theorem conn_at_origin(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(k i j:Ix):
    fullConn A F t r 0 k i j=conn A F t r k i j:=by
  unfold fullConn conn
  simp_rw [inverse_origin,original_D_at_origin]

theorem flat_angle_none(i:Fin 8)(hi:i.val<3):angleOf (.inr i)=none:=by
  simp [angleOf,not_le.mpr hi]

theorem full_flat_metric(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(p:Point5)(i:Fin 8)(hi:i.val<3):
    fullMetric A F t r p (.inr i) (.inr i)=fib F t r i:=by
  simp [fullMetric,fullDiag,angleScale,flat_angle_none i hi,gDiag]

theorem angular_upper_flat_zero(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(p:Point5)(k i:Fin 8)(hi:i.val<3):
    fullConn A F t r p (.inr k) (.inr i) (.inr i)=0:=by
  rw [original_full_conn_pick]
  simp only [fullD,flat_angle_none i hi,zero_add,zero_sub]
  cases e:angleOf (.inr k) with
  | none=>simp
  | some a=>
    change (fullDiag A F t r p (.inr k))⁻¹/2*(-deriv (fun s=>fullMetric A F t r (Function.update p a s) (.inr i) (.inr i)) (p a))=0
    rw [show (fun s=>fullMetric A F t r (Function.update p a s) (.inr i) (.inr i))=
      fun _=>fib F t r i by funext s;exact full_flat_metric A F t r _ i hi]
    simp

theorem full_conn_radial_deriv(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(k:Ix)(i:Fin 8)(hi:i.val<3):
    fullD k (fun t r p=>fullConn A F t r p k (.inr i) (.inr i)) t r 0=
      coordD k (fun t r=>conn A F t r k (.inr i) (.inr i)) t r:=by
  cases k with
  | inl a=>
    change part a (fun t r=>fullConn A F t r 0 (.inl a) (.inr i) (.inr i)) t r=_
    simp_rw [conn_at_origin]
    rfl
  | inr k=>
    cases e:angleOf (.inr k) with
    | none=>simp [fullD,coordD,e]
    | some a=>
      have E:(fun s=>fullConn A F t r (Function.update (0:Point5) a s) (.inr k) (.inr i) (.inr i))=
          fun _=>0:=by funext s;exact angular_upper_flat_zero A F t r _ k i hi
      simp [fullD,coordD,e,E]

def realFiberRicci(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(p:Point5)(i:Fin 8):ℝ:=
  (∑k:Ix,(fullD k (fun t r p=>fullConn A F t r p k (.inr i) (.inr i)) t r p-
    fullD (.inr i) (fun t r p=>fullConn A F t r p k (.inr i) k) t r p))+
  (∑l:Ix,(∑k:Ix,fullConn A F t r p k k l)*fullConn A F t r p l (.inr i) (.inr i))-
  (∑k:Ix,∑l:Ix,fullConn A F t r p k (.inr i) l*fullConn A F t r p l (.inr i) k)

theorem genuine_round_Ricci_row(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(i:Fin 8)(hi:i.val<3):
    realFiberRicci A F t r 0 i=fiberRicci A F t r i:=by
  unfold realFiberRicci fiberRicci
  simp_rw [full_conn_radial_deriv A F t r _ i hi,conn_at_origin]
  simp [fullD,flat_angle_none i hi,coordD]

theorem angleOf_value(i:Fin 8)(a:Fin 5)(h:angleOf (.inr i)=some a):3 ≤ i.val ∧ a.val=i.val-3:=by
  by_cases z:3 ≤ i.val
  · have E:some (⟨i.val-3,by omega⟩:Fin 5)=some a:=by simpa [angleOf,z] using h
    exact ⟨z,(congrArg Fin.val (Option.some.inj E)).symm⟩
  · simp [angleOf,z] at h

theorem actual_round_shear_metric(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(rp:0<r)(p:Point5)
    (i j:Fin 8)(a b:Fin 5)(ia:angleOf (.inr i)=some a)(jb:angleOf (.inr j)=some b):
    fullMetric A (Fdiag A f ε) t r p (.inr i) (.inr j)=
      IIB.RR.sphereChartGram (exp (A r)*r) (fun a=>p a/2) a b/4:=by
  obtain ⟨ile,iv⟩:=angleOf_value i a ia
  obtain ⟨jle,jv⟩:=angleOf_value j b jb
  have eq:i=j↔a=b:=by
    constructor
    · intro E;subst j;exact Fin.ext (iv.trans jv.symm)
    · intro E;subst b;exact Fin.ext (by omega)
  have ni0:i≠0:=by intro h;subst i;norm_num at ile
  have ni1:i≠1:=by intro h;subst i;norm_num at ile
  have V:fib (Fdiag A f ε) t r i=exp (2*A r)*r^2:=by
    unfold fib Fdiag sg ang spin
    simp [not_lt.mpr ile,ni0,ni1]
    rw [show 2*(A r+log r)=2*A r+2*log r by ring,exp_add,show 2*log r=log r+log r by ring,
      exp_add,exp_log rp]
    ring
  rw [actual_round_metric,fullMetric]
  simp only [Sum.inr.injEq,eq,fullDiag,gDiag,Sum.elim_inr,angleScale,ia,V]
  rw [mul_pow,←exp_natCast_mul]
  norm_num <;> (split_ifs <;>ring)

def roundRicciDifference(A:ℝ→ℝ)(f:Field)(ε t r:ℝ):ℝ:=
  realFiberRicci A (Fdiag A f ε) t r 0 0/fib (Fdiag A f ε) t r 0-
  realFiberRicci A (Fdiag A f ε) t r 0 1/fib (Fdiag A f ε) t r 1

theorem original_round_shear_equation(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(rp:0<r)
    (hA:∀r,0 < r →DifferentiableAt ℝ A r)(hAA:DifferentiableAt ℝ (deriv A) r)
    (hf:∀t r,0 < r →fieldReg f t r)
    (htt:DifferentiableAt ℝ (fun s=>ft f s r) t)(hrr:DifferentiableAt ℝ (fr f t) r):
    roundRicciDifference A f ε t r= -2*ε*traceFreeOp A f t r:=by
  unfold roundRicciDifference
  rw [genuine_round_Ricci_row A _ t r 0 (by decide),genuine_round_Ricci_row A _ t r 1 (by decide)]
  exact actual_ricci_shear A f ε t r rp hA hAA hf htt hrr

#print axioms genuine_round_Ricci_row
#print axioms actual_round_shear_metric
#print axioms original_round_shear_equation
end AdS5CFT4.Moduli.UniformShell.Shear
