import AdS5CFT4.Protected.SO6RectangularBasisCard
/-! Unit-normalized traceless generator completeness, in the
actual finite color matrix, extracted from the independently
proved trace-basis resolution. It fixes the exact 1/N subtraction
before any quartic Gram contraction. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset Complex
open AdS5CFT4.Perturbative.QuarticAdjoint AdS5CFT4.Perturbative.AdjointBox
open scoped BigOperators
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
abbrev MatN(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def eGen(B:TraceBasis N ι)(a:ι):MatN N:=((Real.sqrt 2:ℝ):ℂ) • B.T a
def colDim(N:ℕ):ℂ:=(N:ℂ)^2-1

lemma eGen_trace(B:TraceBasis N ι)(a:ι):(eGen B a).trace=0:=by
 simp [eGen,Matrix.trace_smul,B.traceless]
lemma eGen_pair(B:TraceBasis N ι)(a b:ι): (eGen B a*eGen B b).trace=if a=b then 1 else 0:=normalized_pair B a b

theorem eGen_resolution(hN:0<N)(B:TraceBasis N ι)(A:MatN N):
 (∑a:ι,((eGen B a*A).trace) • eGen B a)=project A:=by
 have H:((Real.sqrt 2:ℝ):ℂ)*((Real.sqrt 2:ℝ):ℂ)=2:=by
  exact_mod_cast Real.mul_self_sqrt (by norm_num:0≤(2:ℝ))
 rw [basis_resolution hN B]
 unfold eGen
 apply sum_congr rfl;intro a _
 simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Matrix.smul_apply]
 ext i j
 simp only [Matrix.smul_apply,smul_eq_mul]
 calc _=(((Real.sqrt 2:ℝ):ℂ)*((Real.sqrt 2:ℝ):ℂ))*(B.T a*A).trace*B.T a i j:=by ring
      _=_:=by rw [H]

theorem eGen_trace_dual(hN:0<N)(B:TraceBasis N ι)(A C:MatN N):
 (∑a:ι,(A*eGen B a).trace*(eGen B a*C).trace)=
 (A*C).trace-(A.trace*C.trace)/(N:ℂ):=by
 have E:(∑a:ι,(eGen B a*C).trace • eGen B a)=project C:=eGen_resolution hN B C
 have H:=congrArg (fun x:MatN N=>(A*x).trace) E
 simp only [Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at H
 rw [show (∑a:ι,(A*eGen B a).trace*(eGen B a*C).trace)=
   ∑a:ι,(eGen B a*C).trace*(A*eGen B a).trace by
    apply sum_congr rfl;intro a _;ring,H]
 unfold project
 simp [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
 ring

lemma eGen_components(hN:0<N)(B:TraceBasis N ι)(i j k l:Fin N):
 (∑a:ι,eGen B a i j*eGen B a k l)=
 (if i=l∧j=k then 1 else 0)-(if i=j∧k=l then (N:ℂ)⁻¹ else 0):=by
 have H:=congrArg (fun A:MatN N=>A i j) (eGen_resolution hN B (unit l k))
 simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,unit,Matrix.trace_mul_single,MulOpposite.op_one,one_smul] at H
 rw [show (∑a:ι,eGen B a i j*eGen B a k l)=
   ∑a:ι,eGen B a k l*eGen B a i j by
    apply sum_congr rfl;intro a _;ring,H]
 unfold project
 simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.single_apply,Matrix.one_apply]
 by_cases h:i=j <;>by_cases w:k=l <;>simp [h,w,eq_comm,mul_ite,ite_mul]

theorem eGen_sandwich(hN:0<N)(B:TraceBasis N ι)(X:MatN N):
 (∑a:ι,eGen B a*X*eGen B a)=X.trace • (1:MatN N)-(N:ℂ)⁻¹ • X:=by
 ext i l
 have E(a:ι)(j k:Fin N):
    eGen B a i j*X j k*eGen B a k l=
    X j k*(eGen B a i j*eGen B a k l):=by ring
 simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
 simp_rw [sum_mul,E]
 have F:(∑a:ι,∑k:Fin N,∑j:Fin N,X j k*(eGen B a i j*eGen B a k l))=
   ∑k:Fin N,∑j:Fin N,X j k*((if i=l∧j=k then 1 else 0)-(if i=j∧k=l then (N:ℂ)⁻¹ else 0)):=by
    rw [sum_comm]
    apply sum_congr rfl;intro k _
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    rw [←Finset.mul_sum,eGen_components hN B]
 rw [F]
 simp_rw [mul_sub,Finset.sum_sub_distrib]
 have Q:(∑k:Fin N,∑j:Fin N,X j k*(if i=l∧j=k then 1 else 0))=
    X.trace*(1:MatN N) i l:=by
   by_cases H:i=l <;>simp [H,Matrix.one_apply,Matrix.trace,mul_ite]
 have S:(∑k:Fin N,∑j:Fin N,X j k*(if i=j∧k=l then (N:ℂ)⁻¹ else 0))=
    (N:ℂ)⁻¹*X i l:=by simp [mul_ite,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm,mul_comm]
 rw [Q,S]

theorem eGen_square_sum(hN:0<N)(B:TraceBasis N ι):
 (∑a:ι,eGen B a*eGen B a)=((colDim N)/(N:ℂ)) • (1:MatN N):=by
 simpa only [Matrix.mul_one,Matrix.trace_one,Finset.card_univ,Fintype.card_fin] using
   (show (∑a:ι,eGen B a*(1:MatN N)*eGen B a)=((colDim N)/(N:ℂ)) • (1:MatN N) by
      rw [eGen_sandwich hN B]
      rw [←sub_smul]
      congr 1
      norm_num [colDim]
      field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']
      )

#print axioms eGen_trace_dual
#print axioms eGen_components
#print axioms eGen_sandwich
#print axioms eGen_square_sum
end AdS5CFT4.Protected.RectangularGram
