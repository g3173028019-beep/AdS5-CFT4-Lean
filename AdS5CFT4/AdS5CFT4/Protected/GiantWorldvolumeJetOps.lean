import AdS5CFT4.Protected.GiantWorldvolumeRealJets

/-! Scalar trigonometric, positive square-root, and finite-sum
operations for original real second derivatives of DBI induced
metrics. The square root explicitly requires a positive base value. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Filter Finset
open scoped Topology

theorem jet_affine(x v:ℝ):Jet (fun t=>x+t*v) ⟨x,v,0⟩:=by
 have H:=jet_add (jet_const x) (jet_mul jet_id (jet_const v))
 convert H using 1
 simp [jconst,jadd,jmul]

theorem jet_sin_affine(x v:ℝ):Jet (fun t=>sin (x+t*v)) ⟨sin x,cos x*v,-sin x*v^2/2⟩:=by
 have D(t:ℝ):HasDerivAt (fun r=>sin (x+r*v)) (cos (x+t*v)*v) t:=by
  simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const v).const_add x).sin
 have E:=((((hasDerivAt_id (0:ℝ)).mul_const v).const_add x).cos).mul_const v
 refine ⟨by simp,by simpa using D 0,?_,Eventually.of_forall fun t=>(D t).differentiableAt⟩
 have H:deriv (fun t=>sin (x+t*v))=ᶠ[𝓝 (0:ℝ)](fun t=>cos (x+t*v)*v):=Eventually.of_forall fun t=>(D t).deriv
 apply (E.congr_of_eventuallyEq H).congr_deriv
 simp only [id_eq,zero_mul,add_zero,one_mul];ring

theorem jet_cos_affine(x v:ℝ):Jet (fun t=>cos (x+t*v)) ⟨cos x,-sin x*v,-cos x*v^2/2⟩:=by
 have D(t:ℝ):HasDerivAt (fun r=>cos (x+r*v)) (-sin (x+t*v)*v) t:=by
  simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const v).const_add x).cos
 have E:=((((hasDerivAt_id (0:ℝ)).mul_const v).const_add x).sin.neg).mul_const v
 refine ⟨by simp,by simpa using D 0,?_,Eventually.of_forall fun t=>(D t).differentiableAt⟩
 have H:deriv (fun t=>cos (x+t*v))=ᶠ[𝓝 (0:ℝ)](fun t=>-sin (x+t*v)*v):=Eventually.of_forall fun t=>(D t).deriv
 apply (E.congr_of_eventuallyEq H).congr_deriv
 simp only [id_eq,zero_mul,add_zero,one_mul];ring

theorem jet_sqrt{f:ℝ→ℝ}{u:Data}(F:Jet f u)(hp:0<u.a):Jet (fun t=>sqrt (f t)) (jsqrt u):=by
 have hf:0<f 0:=by rwa [F.val]
 have hs:0<sqrt (f 0):=sqrt_pos.2 hf
 have hn:(2:ℝ)*sqrt (f 0)≠0:=mul_ne_zero (by norm_num) hs.ne'
 have F1:=F.first.sqrt hf.ne'
 have nz:∀ᶠt in 𝓝 (0:ℝ),f t≠0:=F.first.continuousAt.eventually_ne hf.ne'
 refine ⟨by simp [jsqrt,F.val],?_,?_,?_⟩
 · rw [F.val] at F1;exact F1
 · have H:deriv (fun t=>sqrt (f t))=ᶠ[𝓝 (0:ℝ)] (fun t=>deriv f t/(2*sqrt (f t))):=by
    filter_upwards [F.near,nz] with t ht hne using deriv_sqrt ht hne
   have D:=F.second.div ((F.first.sqrt hf.ne').const_mul 2) hn
   apply (D.congr_of_eventuallyEq H).congr_deriv
   simp only [Pi.mul_apply,Pi.ofNat_apply,F.first.deriv,F.val,jsqrt]
   have Z:0<sqrt u.a:=sqrt_pos.2 hp
   field_simp [Z.ne'] <;>ring
 · filter_upwards [F.near,nz] with t ht hne using (ht.hasDerivAt.sqrt hne).differentiableAt

def sumData{ι:Type*}(S:Finset ι)(u:ι→Data):Data:=⟨∑i∈S,(u i).a,∑i∈S,(u i).b,∑i∈S,(u i).c⟩

theorem jet_sum{ι:Type*}(S:Finset ι)(f:ι→ℝ→ℝ)(u:ι→Data)(H:∀i∈S,Jet (f i) (u i)):
 Jet (fun t=>∑i∈S,f i t) (sumData S u):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa [sumData,jconst] using jet_const 0
 | insert i S hi IH=>
  have A:=jet_add (H i (mem_insert_self i S)) (IH (fun j hj=>H j (mem_insert_of_mem hj)))
  simpa [sumData,jadd,sum_insert hi] using A

#print axioms jet_sin_affine
#print axioms jet_cos_affine
#print axioms jet_sqrt
#print axioms jet_sum
end AdS5CFT4.Protected.GiantFluct
