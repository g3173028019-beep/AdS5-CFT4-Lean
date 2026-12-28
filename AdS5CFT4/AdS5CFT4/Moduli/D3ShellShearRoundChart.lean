import AdS5CFT4.Moduli.D3ShellShearWave
import AdS5CFT4.Moduli.D3FluxChart
/-! Restore the actual round S5 chart, rather than interpreting
the five spectator unit tangent rows as five globally flat
directions. Normalized stereographic coordinates θ have unit
metric at the origin and zero genuine first angular derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Shear
open Real Matrix Set Finset
open scoped Matrix BigOperators
abbrev Point5:=Fin 5→ℝ

def sphereScale(p:Point5):ℝ:=(1+(∑i:Fin 5,(p i)^2)/4)⁻¹^2

theorem sphere_scale_pos(p:Point5):0<sphereScale p:=by unfold sphereScale;positivity
theorem sphere_scale_origin:sphereScale 0=1:=by simp [sphereScale]
theorem actual_round_metric(L:ℝ)(p:Point5)(i j:Fin 5):
    IIB.RR.sphereChartGram L (fun a=>p a/2) i j/4=
      L^2*sphereScale p*(if i=j then 1 else 0):=by
  rw [IIB.RR.sphereChartGram,Matrix.of_apply,IIB.RR.stereo_metric,IIB.RR.coord_orth]
  have D:IIB.RR.den (fun a=>p a/2)=1+(∑i:Fin 5,(p i)^2)/4:=by
    unfold IIB.RR.den IIB.RR.δdot
    rw [Finset.sum_div]
    congr 1
    apply sum_congr rfl;intro a _
    ring
  rw [D]
  unfold sphereScale
  ring

theorem angular_origin_jet(a:Fin 5):
    HasDerivAt (fun s:ℝ=>sphereScale (Function.update (0:Point5) a s)) 0 0:=by
  have E:(fun s:ℝ=>sphereScale (Function.update (0:Point5) a s))=
      (fun s:ℝ=>(1+s^2/4)⁻¹^2):=by
    funext s
    unfold sphereScale
    have S:(∑i:Fin 5,(Function.update (0:Point5) a s i)^2)=s^2:=by
      simp [Function.update_apply,ite_pow,Pi.zero_apply,Finset.sum_ite_eq']
    rw [S]
  rw [E]
  have J:HasDerivAt (fun s:ℝ=>1+s^2/4) 0 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).fun_pow 2).div_const 4).const_add 1
  simpa using (J.inv (by norm_num)).fun_pow 2

def angleOf:Ix→Option (Fin 5)
  | .inl _=>none
  | .inr j=>if h:3≤j.val then some ⟨j.val-3,by omega⟩ else none
def angleScale(p:Point5)(k:Ix):ℝ:=match angleOf k with
  | none=>1
  | some _=>sphereScale p

def fullDiag(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(p:Point5)(i:Ix):ℝ:=gDiag A F t r i*angleScale p i
def fullMetric(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(p:Point5)(i j:Ix):ℝ:=
  if i=j then fullDiag A F t r p i else 0
def fullInv(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(p:Point5)(i j:Ix):ℝ:=
  if i=j then (fullDiag A F t r p i)⁻¹ else 0

def fullD(i:Ix)(f:ℝ→ℝ→Point5→ℝ)(t r:ℝ)(p:Point5):ℝ:=
  match i with
  | .inl a=>part a (fun t r=>f t r p) t r
  | .inr j=>match angleOf (.inr j) with
    | none=>0
    | some k=>deriv (fun s=>f t r (Function.update p k s)) (p k)

theorem angleScale_origin(k:Ix):angleScale 0 k=1:=by
  unfold angleScale;split <;>simp [sphere_scale_origin]

theorem angleScale_jet(k:Ix)(a:Fin 5):
    HasDerivAt (fun s:ℝ=>angleScale (Function.update (0:Point5) a s) k) 0 0:=by
  unfold angleScale
  split
  · exact hasDerivAt_const _ _
  · exact angular_origin_jet a

theorem metric_origin(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(i j:Ix):
    fullMetric A F t r 0 i j=metric A F t r i j:=by
  simp [fullMetric,metric,fullDiag,angleScale_origin]
theorem inverse_origin(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(i j:Ix):
    fullInv A F t r 0 i j=invMetric A F t r i j:=by
  simp [fullInv,invMetric,fullDiag,angleScale_origin]

theorem actual_full_metric_inverse(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(p:Point5)(k i:Ix):
    (∑j:Ix,fullMetric A F t r p k j*fullInv A F t r p j i)=if k=i then 1 else 0:=by
  have nz(j:Ix):fullDiag A F t r p j≠0:=by
    unfold fullDiag
    apply mul_ne_zero
    · cases j with
      | inl a=>fin_cases a <;>simp [gDiag,base,(exp_pos _).ne']
      | inr j=>change fib F t r j≠0;unfold fib;positivity
    · unfold angleScale;split
      · norm_num
      · exact (sphere_scale_pos p).ne'
  unfold fullMetric fullInv
  simp only [ite_mul,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  split_ifs <;>simp [nz]

theorem actual_angular_first_zero(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(a:Fin 5)(i j:Ix):
    deriv (fun s=>fullMetric A F t r (Function.update (0:Point5) a s) i j) 0=0:=by
  by_cases e:i=j
  · subst j
    simp only [fullMetric,ite_true,fullDiag]
    simpa using ((angleScale_jet i a).const_mul (gDiag A F t r i)).deriv
  · simp [fullMetric,e]

theorem original_D_at_origin(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(k i j:Ix):
    fullD k (fun t r p=>fullMetric A F t r p i j) t r 0=
      coordD k (fun t r=>metric A F t r i j) t r:=by
  cases k with
  | inl a=>
    change part a (fun t r=>fullMetric A F t r 0 i j) t r=
      part a (fun t r=>metric A F t r i j) t r
    simp_rw [metric_origin]
  | inr k=>
    cases e:angleOf (.inr k) with
    | none=>simp [fullD,coordD,e]
    | some a=>
      simpa [fullD,coordD,e] using actual_angular_first_zero A F t r a i j

#print axioms actual_round_metric
#print axioms angular_origin_jet
#print axioms actual_full_metric_inverse
#print axioms original_D_at_origin
end AdS5CFT4.Moduli.UniformShell.Shear
