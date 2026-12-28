import AdS5CFT4.Moduli.GlobalHKLLFourier
/-! The real compact-time smearing operator and its exact response
on both sine and cosine normal-mode phases. All integrals are
actual interval Lebesgue integrals of the integrable log kernel. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.HKLL
open Real Set MeasureTheory Filter Finset
open scoped BigOperators Interval Topology

def smear(g:ℝ→ℝ)(t:ℝ):ℝ:=(-4/Real.pi)*(∫u in lo..hi,log (cos u)*g (t+u))

theorem logSin_integrable(w:ℝ):
    IntervalIntegrable (fun u=>log (cos u)*sin (w*u)) volume lo hi:=by
  have C:Continuous (fun u:ℝ=>sin (w*u)):=by fun_prop
  exact intervalIntegrable_log_cos.mul_continuousOn C.continuousOn

theorem odd_logSin(w:ℝ):(∫u in lo..hi,log (cos u)*sin (w*u))=0:=by
  let f:=fun u=>log (cos u)*sin (w*u)
  have E:=intervalIntegral.integral_comp_neg (f:=f) (a:=lo) (b:=hi)
  have A: -hi=lo:=by unfold hi lo;ring
  have B: -lo=hi:=by unfold hi lo;ring
  rw [A,B] at E
  have O:(fun u=>f (-u))=(fun u=> -f u):=by
    funext u
    dsimp [f]
    rw [cos_neg, mul_neg,sin_neg]
    ring
  rw [O,intervalIntegral.integral_neg] at E
  change -(∫u in lo..hi,log (cos u)*sin (w*u))=(∫u in lo..hi,log (cos u)*sin (w*u)) at E
  linarith

theorem translatedCos (k:ℕ)(a t:ℝ):
    smear (fun x=>a*cos (2*(k:ℝ)*x)) t=
      (-4/Real.pi)*a*cos (2*(k:ℝ)*t)*cosLogIntegral k:=by
  unfold smear
  have E:(fun u=>log (cos u)*(a*cos (2*(k:ℝ)*(t+u))))=
      fun u=> (a*cos (2*(k:ℝ)*t))*(log (cos u)*cos (2*(k:ℝ)*u))-
        (a*sin (2*(k:ℝ)*t))*(log (cos u)*sin (2*(k:ℝ)*u)):=by
    funext u
    rw [show 2*(k:ℝ)*(t+u)=2*(k:ℝ)*t+2*(k:ℝ)*u by ring,cos_add]
    ring
  rw [E,intervalIntegral.integral_sub ((logCos_integrable k).const_mul _) ((logSin_integrable _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,odd_logSin]
  unfold cosLogIntegral
  ring

theorem translatedSin (k:ℕ)(a t:ℝ):
    smear (fun x=>a*sin (2*(k:ℝ)*x)) t=
      (-4/Real.pi)*a*sin (2*(k:ℝ)*t)*cosLogIntegral k:=by
  unfold smear
  have E:(fun u=>log (cos u)*(a*sin (2*(k:ℝ)*(t+u))))=
      fun u=> (a*sin (2*(k:ℝ)*t))*(log (cos u)*cos (2*(k:ℝ)*u))+
        (a*cos (2*(k:ℝ)*t))*(log (cos u)*sin (2*(k:ℝ)*u)):=by
    funext u
    rw [show 2*(k:ℝ)*(t+u)=2*(k:ℝ)*t+2*(k:ℝ)*u by ring,sin_add]
    ring
  rw [E,intervalIntegral.integral_add ((logCos_integrable k).const_mul _) ((logSin_integrable _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,odd_logSin]
  unfold cosLogIntegral
  ring

theorem smear_integrable {g:ℝ→ℝ}(C:Continuous g)(t:ℝ):
    IntervalIntegrable (fun u=>log (cos u)*g (t+u)) volume lo hi:=by
  have K:Continuous (fun u=>g (t+u)):=C.comp (continuous_const.add continuous_id)
  exact intervalIntegrable_log_cos.mul_continuousOn K.continuousOn

theorem smear_add {g h:ℝ→ℝ}(C:Continuous g)(D:Continuous h)(t:ℝ):
    smear (fun x=>g x+h x) t=smear g t+smear h t:=by
  unfold smear
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (smear_integrable C t) (smear_integrable D t)]
  ring

theorem smear_finite_sum {ι:Type*}(s:Finset ι)(g:ι→ℝ→ℝ)(C:∀i∈s,Continuous (g i))(t:ℝ):
    smear (fun x=>∑i∈s,g i x) t=∑i∈s,smear (g i) t:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [smear]
  | @insert i s ni ih=>
    simp only [sum_insert ni]
    have K:Continuous (fun x=>∑j∈s,g j x):=by
      apply continuous_finsetSum
      intro j hj
      exact C j (mem_insert_of_mem hj)
    rw [smear_add (C i (mem_insert_self _ _)) K,ih (fun j hj=>C j (mem_insert_of_mem hj))]

#print axioms odd_logSin
#print axioms translatedCos
#print axioms translatedSin
#print axioms smear_finite_sum
end AdS5CFT4.Moduli.GlobalKG.HKLL
