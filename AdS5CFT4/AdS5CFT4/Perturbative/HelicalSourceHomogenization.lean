import AdS5CFT4.Perturbative.HelicalMarkedPowers
import AdS5CFT4.Perturbative.HelicalProjectionMoments
/-! # Connecting the definite-occupation generating polynomial to marked currents
The actual source has a symmetric off-diagonal entry r. Moving the source
entirely to one side replaces the two entries r,r by 1,r²; their product
and both diagonal entries are unchanged. This argument stays valid even
at r=0, without inverting a singular similarity transformation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer.Projection
open Complex Matrix Polynomial XXX CircularCurve MagnonRep Finset
open scoped BigOperators Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
def pos (r:ℂ):ℂ:=(1+r^2)/2
def negS (r:ℂ):ℂ:=(1-r^2)/2
theorem K_entries (a:ℝ) (r:ℂ) (S:scale a≠0):
    scale a • K (rapidity a) r=!![
      pos r*(Real.cos a:ℂ)+negS r*(I*(Real.sin a:ℂ)), I*(Real.sin a:ℂ)*r;
      I*(Real.sin a:ℂ)*r, pos r*(Real.cos a:ℂ)-negS r*(I*(Real.sin a:ℂ))]:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [K,pos,negS,rapidity] <;>
    field_simp [S] <;>unfold scale <;>simp only [←Complex.ofReal_sin,←Complex.ofReal_cos] <;>ring
theorem twin (a d:ℝ) (r:ℂ) (S:scale a≠0):
    let U:=(scale a • K (rapidity a) r)*rot (-d)
    let V:=pos r • P a d+negS r • Q a d
    U.trace=V.trace ∧ U.det=V.det:=by
  dsimp only;rw [K_entries a r S];unfold P Q
  rw [←smul_mul_assoc,←smul_mul_assoc,←Matrix.add_mul]
  let c:ℂ:=Real.cos a;let v:ℂ:=I*(Real.sin a:ℂ)
  have J:pos r • half a+negS r • (v • (!![(1:ℂ),1;-1,-1]:HMat))=
      !![pos r*c+negS r*v,v;v*r^2,pos r*c-negS r*v]:=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [half,c,v,pos,negS] <;>ring
  rw [J];constructor
  · simp [rot,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,c,v]
  · rw [Matrix.det_mul,Matrix.det_mul];apply congrArg (·*(rot (-d)).det)
    simp [Matrix.det_fin_two,c,v];ring
theorem eval_curve (A B:HMat) (n:ℕ) (w:ℂ):(curve A B n).eval w=((A+w • B)^n).trace:=by
  let f:=Polynomial.evalRingHom w
  have E:(mark A B).map f=A+w • B:=by ext i j;simp [mark,f,Matrix.map_apply];exact mul_comm _ _
  calc _= ((mark A B^n).map f).trace:=(AddMonoidHom.map_trace f ((mark A B)^n))
       _=_:=by rw [Matrix.map_pow,E]
theorem homogeneous_at {a:ℝ} (S:scale a≠0) (m:ℤ) {n:ℕ} (N:n≠0) (r:ℝ):
    let d:=2*Real.pi*m/n
    (2*scale a)^n*(src (seq d) (rapidity a) 0 n).eval ((r:ℂ)^2)=
    (1+(r:ℂ)^2)^n*(curve (P a d) (Q a d) n).eval (negS r/pos r):=by
  dsimp only;let d:ℝ:=2*Real.pi*m/n
  have H:pos (r:ℂ)≠0:=by
    have : (1:ℝ)+r^2≠0:=by positivity
    unfold pos;apply div_ne_zero _ (by norm_num);exact_mod_cast this
  let U:=(scale a • K (rapidity a) (r:ℂ))*rot (-d)
  let V:=pos (r:ℂ) • P a d+negS (r:ℂ) • Q a d
  have F:V=pos (r:ℂ) • (P a d+(negS r/pos r) • Q a d):=by simp [V,smul_add,smul_smul,H,mul_div_cancel₀, mul_comm (pos _)]
  have G: (U^n).trace=(V^n).trace:=by rw [recurrence,recurrence,(twin a d r S).1,(twin a d r S).2]
  have H1: (U^n).trace=(scale a)^n*((K (rapidity a) r*rot (-d))^n).trace:=by simp [U,smul_mul_assoc,smul_pow,Matrix.trace_smul,smul_eq_mul]
  have H2: (V^n).trace=pos (r:ℂ)^n*(curve (P a d) (Q a d) n).eval (negS r/pos r):=by rw [F,smul_pow,Matrix.trace_smul,smul_eq_mul,eval_curve]
  rw [H1,H2] at G
  rw [physical_source _ r n N m,mul_pow,mul_assoc,G,←mul_assoc,←mul_pow,show 2*pos (r:ℂ)=1+(r:ℂ)^2 by unfold pos;ring]
theorem degree (A B:HMat) (n:ℕ):(curve A B n).natDegree≤n:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro k K
  have H:=mark_bound (A:=A) (B:=B) (r:=1+‖A‖) (s:=‖B‖) (by linarith [norm_nonneg A]) (norm_nonneg _) (by linarith) le_rfl n k
  simp only [Nat.choose_eq_zero_of_lt K,Nat.cast_zero,zero_mul,norm_le_zero_iff] at H;rw [tr_coeff,H,Matrix.trace_zero]
def lifted (A B:HMat) (n:ℕ):Polynomial ℂ:=∑k∈range (n+1),C ((curve A B n).coeff k)*(1-X)^k*(1+X)^(n-k)
theorem source_identity {a:ℝ} (S:scale a≠0) (m:ℤ) {n:ℕ} (N:n≠0):
    let d:=2*Real.pi*m/n
    C ((2*scale a)^n)*src (seq d) (rapidity a) 0 n=lifted (P a d) (Q a d) n:=by
  dsimp only;let d:ℝ:=2*Real.pi*m/n
  apply Polynomial.eq_of_infinite_eval_eq;apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).mono
  rintro _ ⟨t,rfl⟩;let r:=Real.sqrt (t:ℝ)
  have R:(r:ℂ)^2=(t:ℂ):=by dsimp [r];rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity)];rfl
  have T:(1:ℂ)+(t:ℂ)≠0:=by exact_mod_cast (show 1+t≠0 by omega)
  change (C ((2*scale a)^n)*src (seq d) (rapidity a) 0 n).eval (t:ℂ)=(lifted (P a d) (Q a d) n).eval (t:ℂ)
  rw [eval_mul,eval_C,←R,homogeneous_at S m N r,eval_eq_sum_range' (Nat.lt_succ_of_le (degree _ _ n)),Finset.mul_sum]
  simp only [lifted,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_sub,eval_add,eval_X,eval_one,negS,pos,R]
  apply Finset.sum_congr rfl;intro k K;have E:n=k+(n-k):=by have:=mem_range.mp K;omega
  rw [div_div_div_cancel_right₀ (by norm_num: (2:ℂ)≠0),div_pow]
  nth_rw 1 [E,pow_add];field_simp [T] <;>ring
end AdS5CFT4.Perturbative.HelicalTransfer.Projection
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.Projection.source_identity
