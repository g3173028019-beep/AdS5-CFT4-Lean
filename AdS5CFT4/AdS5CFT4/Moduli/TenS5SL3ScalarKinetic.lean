import AdS5CFT4.Moduli.TenS5SL3Block
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
lemma actual_block_jet(P Q:ℝ→Mat3)(Pd Qd:Mat3)(HP:∀a b,HasDerivAt (fun x=>P x a b) (Pd a b) 0)(HQ:∀a b,HasDerivAt (fun x=>Q x a b) (Qd a b) 0)(i j:BIdx):HasDerivAt (fun x=>blockMat 1 (P x) (Q x) i j) (blockMat 0 Pd Qd i j) 0:=by
 cases i with
 | inl a=>cases j with
   | inl b=>simpa [blockMat] using hasDerivAt_const (0:ℝ) (if a=b then (1:ℝ) else 0)
   | inr b=>simpa [blockMat] using hasDerivAt_const (0:ℝ) (0:ℝ)
 | inr u=>cases j with
   | inl b=>simpa [blockMat] using hasDerivAt_const (0:ℝ) (0:ℝ)
   | inr v=>
     rcases u with ⟨a,p⟩;rcases v with ⟨b,q⟩
     by_cases h:a=b
     · subst b;by_cases hp:a<3
       · simpa [blockMat,atHalf,hp] using HP p q
       · simpa [blockMat,atHalf,hp] using HQ p q
     · simpa [blockMat,h] using hasDerivAt_const (0:ℝ) (0:ℝ)
/-- Arbitrary actual physical multiplicity matrix derivative, BHS
original M entries in signed 27 basis. -/
theorem actual_sector_upper_jet(P Q:ℝ→Mat3)(Pd Qd:Mat3)(HP:∀a b,HasDerivAt (fun x=>P x a b) (Pd a b) 0)(HQ:∀a b,HasDerivAt (fun x=>Q x a b) (Qd a b) 0)(i j:Idx):HasDerivAt (fun x=>sectorUpper (P x) (Q x) i j) (signedPush (blockMat 0 Pd Qd) i j) 0:=by
 unfold sectorUpper signedPush
 exact ((actual_block_jet P Q Pd Qd HP HQ (newLabel i) (newLabel j)).const_mul (bs (newLabel i))).mul_const (bs (newLabel j))
def sectorUpperDiff(P Q:ℝ→Mat3):M27:=fun i j=>deriv (fun x=>sectorUpper (P x) (Q x) i j) 0
def sectorLowerDiff(P Q:ℝ→Mat3):M27:=fun i j=>deriv (fun x=>sectorLower (P x) (Q x) i j) 0
def originalSectorK(P Q:ℝ→Mat3):ℝ:=(1/24)*(sectorLowerDiff P Q*sectorUpperDiff P Q).trace
/-- Actual full 27 derivative action = six copies of 3×3 inverse
matrix trace, hence exact 1/4 normalization. -/
theorem actual_sector_K(P Q:ℝ→Mat3)(Pd Qd:Mat3)(HP:∀a b,HasDerivAt (fun x=>P x a b) (Pd a b) 0)(HQ:∀a b,HasDerivAt (fun x=>Q x a b) (Qd a b) 0):originalSectorK P Q=(1/4)*(Pd*Qd).trace:=by
 have A:sectorUpperDiff P Q=signedPush (blockMat 0 Pd Qd):=by ext i j;exact (actual_sector_upper_jet P Q Pd Qd HP HQ i j).deriv
 have B:sectorLowerDiff P Q=signedPush (blockMat 0 Qd Pd):=by ext i j;exact (actual_sector_upper_jet Q P Qd Pd HQ HP i j).deriv
 unfold originalSectorK;rw [A,B]
 rw [←actual_pull_trace ((signedPush (blockMat 0 Qd Pd))*(signedPush (blockMat 0 Pd Qd))),actual_pull_mul,actual_pull_push,actual_pull_push,actual_block_mul,actual_block_trace,Matrix.trace_mul_comm Qd Pd];ring
/-- Conventional inverse derivative follows from actual finite 3×3
differentiation P(x)Q(x)=1. -/
theorem actual_sector_inverse_jet(P Q:ℝ→Mat3)(Pd Qd:Mat3)(HP:∀a b,HasDerivAt (fun x=>P x a b) (Pd a b) 0)(HQ:∀a b,HasDerivAt (fun x=>Q x a b) (Qd a b) 0)(Hinv:∀x,P x*Q x=1)(Hrev:Q 0*P 0=1):Qd= -(Q 0*Pd*Q 0):=by
 have E:Pd*Q 0+P 0*Qd=0:=by
   ext i j
   have H:HasDerivAt (fun x=>∑k:Tri,P x i k*Q x k j) ((Pd*Q 0+P 0*Qd) i j) 0:=by
     apply (HasDerivAt.fun_sum (fun k _=>(HP i k).fun_mul (HQ k j))).congr_deriv
     simp only [Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib]
   have F:(fun x:ℝ=>∑k:Tri,P x i k*Q x k j)=(fun _=>(1:Mat3) i j):=by funext x;exact congrArg (fun A:Mat3=>A i j) (Hinv x)
   have J:=H.deriv;rw [F] at J;simp at J;exact J.symm
 have T:P 0*Qd= -(Pd*Q 0):=by
   calc _=(Pd*Q 0+P 0*Qd)-Pd*Q 0:=by abel
        _=_:=by rw [E,zero_sub]
 calc _=Q 0*(P 0*Qd):=by rw [←Matrix.mul_assoc,Hrev,one_mul]
      _=_:=by rw [T,Matrix.mul_neg,←Matrix.mul_assoc]
/-- Physical SL3/SO3 five-scalar sigma metric from literal original
E6 action and inverse-matrix entry jets, no guessed sigma metric. -/
theorem actual_sector_sigma(P Q:ℝ→Mat3)(Pd Qd:Mat3)(HP:∀a b,HasDerivAt (fun x=>P x a b) (Pd a b) 0)(HQ:∀a b,HasDerivAt (fun x=>Q x a b) (Qd a b) 0)(Hinv:∀x,P x*Q x=1)(Hrev:Q 0*P 0=1):originalSectorK P Q= -(1/4:ℝ)*(Q 0*Pd*Q 0*Pd).trace:=by
 rw [actual_sector_K P Q Pd Qd HP HQ,actual_sector_inverse_jet P Q Pd Qd HP HQ Hinv Hrev,Matrix.mul_neg,Matrix.trace_neg]
 have E:(Pd*(Q 0*Pd*Q 0)).trace=(Q 0*Pd*Q 0*Pd).trace:=Matrix.trace_mul_comm _ _
 rw [E];ring
#print axioms actual_sector_upper_jet
#print axioms actual_sector_K
#print axioms actual_sector_inverse_jet
#print axioms actual_sector_sigma
end AdS5CFT4.Moduli.ChiralSL3
