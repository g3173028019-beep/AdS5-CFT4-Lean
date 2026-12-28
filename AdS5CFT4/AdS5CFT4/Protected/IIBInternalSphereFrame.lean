import AdS5CFT4.Protected.IIBInternalReflection
/-! Connect the actual normalized stereographic tangent vectors to
the same rank-one reflection whose 3-form Hodge components were
computed. The radius direction is column zero, the normalized
tangent directions are the five other columns. No assumed
orientation or tangent matrix is fitted to the KK spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open AdS5CFT4.Moduli.IIB.RR
open Finset Complex
open scoped BigOperators
def reflectionW(y:FChart):Chart6:=Fin.cons 1 (fun i=> -y i)
lemma q_reflection(y:FChart):q6 (reflectionW y)=den y:=by
 unfold q6 reflectionW den δdot
 rw [Fin.sum_univ_succ]
 simp only [Fin.cons_zero,one_pow,Fin.cons_succ,neg_sq]
 congr 1
 apply sum_congr rfl;intro i _;ring
theorem radius_reflection(y:FChart):sphereMap y=rCol (reflectionW y) 0:=by
 unfold rCol
 rw [q_reflection]
 funext i
 refine Fin.cases ?_ (fun j=>?_) i
 · simp [sphereMap,reflectionW,basis6,stereo,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
 · simp [sphereMap,reflectionW,basis6,stereo,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;>ring
def dirSphere(y u:FChart):Chart6:=Fin.cons (sVel y u).1 (sVel y u).2
lemma actual_sphere_deriv(y u:FChart):
 fderiv ℝ sphereMap y u=dirSphere y u:=by
 have A:HasDerivAt (fun t:ℝ=>y+t • u) u 0:=by
   simpa only [id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add y
 have D:=dstereo A
 simp only [zero_smul,add_zero] at D
 have E:HasDerivAt (fun t:ℝ=>sphereMap (y+t • u)) (dirSphere y u) 0:=by
   apply hasDerivAt_pi.mpr;intro i
   refine Fin.cases ?_ (fun j=>?_) i
   · let p:ℝ×FChart→L[ℝ] ℝ:=ContinuousLinearMap.fst ℝ ℝ FChart
     have F:HasDerivAt (fun t:ℝ=>p (stereo (y+t • u))) (p (sVel y u)) 0:=
       p.hasFDerivAt.comp_hasDerivAt 0 D
     simpa [sphereMap,dirSphere,p] using F
   · let p:ℝ×FChart→L[ℝ] ℝ:=(ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ FChart)
     have F:HasDerivAt (fun t:ℝ=>p (stereo (y+t • u))) (p (sVel y u)) 0:=
       p.hasFDerivAt.comp_hasDerivAt 0 D
     simpa [sphereMap,dirSphere,p] using F
 have hF:HasFDerivAt sphereMap (fderiv ℝ sphereMap y) (y+(0:ℝ) • u):=by simpa using ((sphereSmooth.differentiable (by norm_num) y).hasFDerivAt)
 funext i
 let p:Chart6→L[ℝ] ℝ:=ContinuousLinearMap.proj i
 have G:HasFDerivAt (fun z=>sphereMap z i) (p.comp (fderiv ℝ sphereMap y)) (y+(0:ℝ) • u):=
   p.hasFDerivAt.comp _ hF
 have F0:=G.comp_hasDerivAt (0:ℝ) A
 have F:HasDerivAt (fun t:ℝ=>sphereMap (y+t • u) i) (fderiv ℝ sphereMap y u i) 0:=by
   simpa [Function.comp_def,p] using F0
 exact F.unique (hasDerivAt_pi.mp E i)
lemma dot_coord(y:FChart)(i:Fin 5):δdot y (coordE i)=y i:=by
 unfold δdot coordE
 simp_rw [mul_ite,mul_one,mul_zero]
 simp
theorem tangent_reflection(y:FChart)(i:Fin 5):
 fderiv ℝ sphereMap y (coordE i)=(2/den y) • rCol (reflectionW y) i.succ:=by
 rw [actual_sphere_deriv]
 have D:=den_pos y
 unfold rCol;rw [q_reflection]
 funext j
 refine Fin.cases ?_ (fun k=>?_) j
 · simp [dirSphere,sVel,dot_coord,reflectionW,basis6,coordE,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,eq_comm]
   field_simp [D.ne'] <;>ring
 · simp [dirSphere,sVel,dot_coord,reflectionW,basis6,coordE,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,eq_comm]
   by_cases h:i=k <;>simp [h,Ne.symm] <;>field_simp [D.ne'] <;>ring

end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.radius_reflection
#print axioms AdS5CFT4.Protected.KK.InternalTwo.tangent_reflection
