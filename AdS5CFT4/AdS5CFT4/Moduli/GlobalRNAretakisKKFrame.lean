import AdS5CFT4.Moduli.GlobalRNAretakisNeutralMode
/-! An actual horizon-regular orthonormal external frame, unlike the
static exterior frame with √f in a denominator. The signed trace of
any Hessian in it is exactly the original inverse-metric contraction. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN.Aretakis
open Black Black.Ix
open scoped BigOperators Topology

def regularFrame (s f:ℝ)(i:Fin 5):Ix→ℝ
  | v=>if i=0∨i=1 then 1 else 0
  | r=>if i=0 then (f-1)/2 else if i=1 then (f+1)/2 else 0
  | x a=>if i=Fin.natAdd 2 a then 1/s else 0

theorem actual_frame_ortho {s:ℝ}(sp:0<s)(f:ℝ)(i j:Fin 5):
    sum5 (fun a=>sum5 (fun b=>metric 1 s f a b*
      regularFrame s f i a*regularFrame s f j b))=EqualR.extMetric i j:=by
  fin_cases i <;>fin_cases j <;>simp [sum5,metric,regularFrame,EqualR.extMetric,
    EqualR.extSign,Fin.sum_univ_three] <;>field_simp [sp.ne'] <;>ring

theorem actual_frame_inverse {s:ℝ}(sp:0<s)(f:ℝ)(a b:Ix):
    (∑i:Fin 5,EqualR.extSign i*regularFrame s f i a*regularFrame s f i b)=
      inverse 1 s f a b:=by
  rcases a with (_|_|a) <;>rcases b with (_|_|b)
  all_goals try fin_cases a
  all_goals try fin_cases b
  all_goals norm_num [regularFrame,EqualR.extSign,inverse,Fin.sum_univ_succ]
  all_goals field_simp [sp.ne'] <;>ring

def actualHessian (L H a:ℝ)(u:ℝ→ℝ→ℝ)(t s:ℝ)(i j:Ix):ℝ:=
    scalarDirection i (scalarDirection j u) t s-
      sum5 (fun k=>Global.roundConnection (RN.lapse L (RN.mass L H a) a) s k i j*
          scalarDirection k u t s)

def frameHessian (L H a:ℝ)(u:ℝ→ℝ→ℝ)(t s:ℝ)(n:Fin 5):ℝ:=
    let f:=RN.lapse L (RN.mass L H a) a s
    sum5 (fun i=>sum5 (fun j=>actualHessian L H a u t s i j*
      regularFrame s f n i*regularFrame s f n j))

theorem actual_hessian_trace (L H a:ℝ)(u:ℝ→ℝ→ℝ)(t:ℝ){s:ℝ}(sp:0<s):
    (∑n:Fin 5,EqualR.extSign n*frameHessian L H a u t s n)=physicalWave L H a u t s:=by
  let f:=RN.lapse L (RN.mass L H a) a s
  let B:=actualHessian L H a u t s
  change (∑n:Fin 5,EqualR.extSign n*sum5 (fun i=>sum5 (fun j=>B i j*
      regularFrame s f n i*regularFrame s f n j)))=
    sum5 (fun i=>sum5 (fun j=>inverse 1 s f i j*B i j))
  have E(i j:Ix):
      (∑n:Fin 5,EqualR.extSign n*(B i j*regularFrame s f n i*regularFrame s f n j))=
        inverse 1 s f i j*B i j:=by
    calc
      _=(∑n:Fin 5,EqualR.extSign n*regularFrame s f n i*regularFrame s f n j)*B i j:=by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _=_:=by rw [actual_frame_inverse sp]
  simp only [sum5,Fin.sum_univ_three,mul_add,Finset.sum_add_distrib] 
  simp only [E]

#print axioms actual_frame_ortho
#print axioms actual_frame_inverse
#print axioms actual_hessian_trace
end AdS5CFT4.Moduli.Global.RN.Aretakis
