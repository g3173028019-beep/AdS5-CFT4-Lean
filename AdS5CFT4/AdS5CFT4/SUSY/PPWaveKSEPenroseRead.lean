import AdS5CFT4.SUSY.PPWaveKSECartan
import AdS5CFT4.SUSY.PPWaveKSEFlux
import AdS5CFT4.Perturbative.PenroseFiveForm
/-! Independent coordinate/flux normalization bridge from
the project's previously measured Penrose geometry (μ=1)
to BFHP source λ=1/2. Reflect the first A-axis, reverse
the sign of the passive null coordinate. No GS spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators
open AdS5CFT4.Perturbative
def reflectA(a:Fin 4):ℝ:=if a=0 then -1 else 1
def flatten(x:Trans→ℝ):PPWave.Trans:=Fin.append (fun a=>reflectA a*x (Sum.inl a)) (fun b=>x (Sum.inr b))
def toPenrose(X:Tangent):PPWave.Tangent:=⟨X.u,-X.v,flatten X.z⟩
lemma dot_flat(x y:Trans→ℝ):PPWave.dot (flatten x) (flatten y)=∑i,x i*y i:=by
 unfold flatten
 rw [Penrose.dot_append,Fintype.sum_sum_type]
 unfold Penrose.d4
 congr 1
 apply Finset.sum_congr rfl
 intro i hi
 change reflectA i*x (Sum.inl i)*(reflectA i*y (Sum.inl i))=x (Sum.inl i)*y (Sum.inl i)
 unfold reflectA
 split_ifs <;>ring
theorem same_actual_metric(x:Trans→ℝ)(X Y:Tangent):
 metric (1/2) x X Y=PPWave.metric (flatten x) (toPenrose X) (toPenrose Y):=by
 rw [actual_metric]
 unfold PPWave.metric toPenrose sqX
 rw [dot_flat,dot_flat]
 simp only [pow_two]
 ring
abbrev Five:=Fin 5→Tangent
def sourceAFrame(v:Five):Matrix (Fin 5) (Fin 5) ℝ:=fun i j=>
 Fin.cases ((v j).u) (fun a:Fin 4=>(v j).z (Sum.inl a)) i
def sourceSFrame(v:Five):Matrix (Fin 5) (Fin 5) ℝ:=fun i j=>
 Fin.cases ((v j).u) (fun b:Fin 4=>(v j).z (Sum.inr b)) i
def D:Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal (Fin.cases 1 reflectA)
lemma Ddet:D.det= -1:=by
 rw [D,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ,reflectA]
lemma reflected_A_read(v:Five):
 PPWaveFlux.aLimit 1 (fun j=>toPenrose (v j))=D*sourceAFrame v:=by
 ext i j
 rw [D,Matrix.diagonal_mul]
 refine Fin.cases ?_ (fun a=>?_) i
 · simp [PPWaveFlux.aLimit,sourceAFrame,toPenrose]
 · simp [PPWaveFlux.aLimit,sourceAFrame,toPenrose,flatten,reflectA,Fin.append_left]
lemma reflected_S_read(v:Five):
 PPWaveFlux.sLimit 1 (fun j=>toPenrose (v j))=sourceSFrame v:=by
 ext i j
 refine Fin.cases ?_ (fun a=>?_) i
 · simp [PPWaveFlux.sLimit,sourceSFrame,toPenrose]
 · simp only [PPWaveFlux.sLimit,sourceSFrame,Fin.cases_succ,toPenrose,flatten,ite_self,one_mul]
   exact Fin.append_right _ _ a
/-- The independently derived physical gs F₅ coefficient
is 4(detS−detA). Explicit regular polar tangent frame at
r_A=r_S=1; its source-rescaled value is F/8. -/
theorem same_Flux_read(v:Five):
 (4*((PPWaveFlux.sLimit 1 (fun j=>toPenrose (v j))).det-(PPWaveFlux.aLimit 1 (fun j=>toPenrose (v j))).det))/8=
 (1/2:ℝ)*((sourceAFrame v).det+(sourceSFrame v).det):=by
 rw [reflected_A_read,reflected_S_read,Matrix.det_mul,Ddet]
 ring
#print axioms same_actual_metric
#print axioms same_Flux_read
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
