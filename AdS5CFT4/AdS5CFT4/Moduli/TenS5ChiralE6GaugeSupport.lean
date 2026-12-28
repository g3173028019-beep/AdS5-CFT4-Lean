import AdS5CFT4.Moduli.TenS5ChiralE6WeightedGauge
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset Matrix ChiralTTGeometry
open scoped BigOperators Matrix
lemma actual_support_zero(n:Idx)(h:xSign n=0):supportReal n=0:=by simp [supportReal,xSupp,h]
lemma actual_support_one(n:Idx)(h:xSign n≠0):supportReal n=1:=by simp [supportReal,xSupp,h]
lemma actual_support_zero_imp(n:Idx)(h:supportReal n=0):xSign n=0:=by by_contra hn;rw [actual_support_one n hn] at h;norm_num at h
lemma cert_Xdiag:∀n:Idx,xEntryZ n n=0:=by decide
lemma actual_Xdiag(n:Idx):X n n=0:=by have H:=congrArg (fun x:ℤ=>(x:ℝ)) (cert_Xdiag n);simpa [X,mono,xEntryZ] using H
lemma actual_Xcol_zero(i j:Idx)(h:xSign j=0):X i j=0:=by simp [X,mono,h]
lemma actual_Xrow_zero(i j:Idx)(h:xSign i=0):X i j=0:=by
 have H:=congrArg (fun M:M27=>M j i) actual_Xtranspose;change X i j=X j i at H
 rw [H,actual_Xcol_zero j i h]
lemma actual_Psquare:P*P=P:=by
 unfold P;rw [diagonal_mul_diagonal];ext i j;by_cases h:i=j
 · subst j;simp [Matrix.diagonal,supportReal,xSupp] <;>split_ifs <;>norm_num
 · simp [Matrix.diagonal,h]
lemma actual_XP:X*P=X ∧ P*X=X:=by
 constructor
 · ext i j;unfold P;rw [Matrix.mul_diagonal];by_cases h:xSign j=0
   · rw [actual_Xcol_zero i j h];simp
   · rw [actual_support_one j h];ring
 · ext i j;unfold P;rw [Matrix.diagonal_mul];by_cases h:xSign i=0
   · rw [actual_Xrow_zero i j h];simp
   · rw [actual_support_one i h];ring
lemma actual_K_active(d:Vec)(g:Pair15)(n:Idx)(hw:kWeight d g n≠0):jSign g n≠0:=by intro h;apply hw;simp [kWeight,h]
/-- For a mixed SO6 pair, every nonzero dressed gauge transition
connects opposite sides of the genuine chiral projector support. -/
lemma actual_mixed_support(d:Vec)(g:Pair15)(n:Idx)(hm:mixed g=true)(hw:kWeight d g n≠0):supportReal n+supportReal (jPartner g n)=1:=by
 unfold supportReal;exact_mod_cast (cert_mixed_path g n hm).2 (actual_K_active d g n hw)
lemma actual_gauge_support(g:Pair15):supportReal (.inl g)=if mixed g then 0 else 1:=by
 have H:=congrArg (fun x:ℤ=>(x:ℝ)) (cert_gauge_support g)
 by_cases h:mixed g=true <;>simpa [supportReal,h] using H
/-- Inside I or J, the true signed gauge action commutes with X,
including all anisotropic coset weights (not just round commutation). -/
theorem actual_inside_Kcomm(d:Vec)(tp:∀i,0<d i)(g:Pair15)(hm:mixed g=false):K d g*X=X*K d g:=by
 unfold K X;rw [actual_mono_mul,actual_mono_mul];ext i j
 have H:=cert_inside_path g j hm
 have E:kWeight d g (xPartner j)*(xSign j:ℝ)=(xSign (jPartner g j):ℝ)*kWeight d g j:=by
   have Z:((jSign g (xPartner j):ℤ):ℝ)*(xSign j:ℝ)=(xSign (jPartner g j):ℝ)*(jSign g j:ℝ):=by exact_mod_cast H.2.1
   unfold kWeight;rw [actual_ratio d tp g (xPartner j),actual_ratio d tp g j]
   by_cases hx:xSign j=0
   · have U:(xSign (jPartner g j):ℝ)*(jSign g j:ℝ)=0:=by rw [←Z];simp [hx]
     rw [show (xSign j:ℝ)=0 by exact_mod_cast hx,mul_zero,←mul_assoc,U,zero_mul]
   · have V:ratioValue d g (xPartner j)=ratioValue d g j:=by unfold ratioValue;rw [H.2.2 hx]
     rw [V];linear_combination (ratioValue d g j)*Z
 change (if i=jPartner g (xPartner j) then kWeight d g (xPartner j)*(xSign j:ℝ) else 0)=(if i=xPartner (jPartner g j) then (xSign (jPartner g j):ℝ)*kWeight d g j else 0)
 rw [H.1,E]
lemma actual_inside_Ktcomm(d:Vec)(tp:∀i,0<d i)(g:Pair15)(hm:mixed g=false):X*(K d g)ᵀ=(K d g)ᵀ*X:=by
 have H:=congrArg Matrix.transpose (actual_inside_Kcomm d tp g hm);rw [Matrix.transpose_mul,Matrix.transpose_mul,actual_Xtranspose] at H;exact H
section Generic
variable {ι:Type*}[Fintype ι][DecidableEq ι]
lemma actual_left_mono(f:ι→ι)(w:ι→ℝ)(H:∀n,f (f n)=n)(A:Matrix ι ι ℝ)(i j:ι):(mono f w*A) i j=w (f i)*A (f i) j:=by
 rw [Matrix.mul_apply,sum_eq_single (f i)]
 · simp [mono,H]
 · intro k _ hk;have N:i≠f k:=by intro h;apply hk;rw [h,H]
   simp [mono,N]
 · simp
/-- Sparse actual conjugate component, generic matrix A. -/
lemma actual_mono_sandwich(f:ι→ι)(w:ι→ℝ)(H:∀n,f (f n)=n)(A:Matrix ι ι ℝ)(i j:ι):(mono f w*A*(mono f w)ᵀ) i j=w (f i)*A (f i) (f j)*w (f j):=by
 rw [Matrix.mul_apply,sum_eq_single (f j)]
 · rw [actual_left_mono f w H];simp [mono,H]
 · intro k _ hk;have N:j≠f k:=by intro h;apply hk;rw [h,H]
   simp [mono,N]
 · simp
end Generic
#print axioms actual_Xdiag
#print axioms actual_XP
#print axioms actual_mixed_support
#print axioms actual_inside_Kcomm
#print axioms actual_inside_Ktcomm
#print axioms actual_mono_sandwich
end AdS5CFT4.Moduli.ChiralE6
