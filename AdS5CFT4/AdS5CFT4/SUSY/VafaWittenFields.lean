import AdS5CFT4.SUSY.VafaWittenQuadratic
/-! Actual local VW equations in the oriented flat Euclidean
chart. Source Eq. (3.1) of hep-th/9702106 with Hermitian
D=∂+i[A,·] is converted by A'=iA, B'=iB, C'=iC to
anti-Hermitian D'=∂+[A',·]. In this convention the two
nonlinear terms of the second equation have real negative
coefficients. The source twisted fermion fixed-point
conditions are input; the actual colour and coordinate
field residuals, three-component reduction, and ASD branch
below are independently computed. -/
noncomputable section
open scoped Matrix BigOperators
namespace AdS5CFT4.SUSY.VafaWitten
open KapustinWitten AdS5CFT4.Gauge
variable {N:ℕ}
def divB(A:One N)(b:Three N)(i:Ix):M N:=
 ∑k:Ix,cov continuum A k (Bmat b k i)
def first(A:One N)(b:Three N)(C:M N)(i:Ix):M N:=
 cov continuum A i C + (Real.sqrt 2:ℂ) • divB A b i
def curvaturePlus(A:One N):Two (M N):=selfDual (slots (curv continuum A))
def second(A:One N)(b:Three N)(C:M N):Two (M N):=
 curvaturePlus A-(1/2:ℂ) • slots (bQuadratic b)-
 ((Real.sqrt 2:ℂ)⁻¹) • slots (cBracket b C)
def equations(A:One N)(b:Three N)(C:M N):Prop:=(∀i,first A b C i=0)∧second A b C=0
theorem second_selfdual(A:One N)(b:Three N)(C:M N):star2 (second A b C)=second A b C:=by
 simp [second,curvaturePlus,star_self,quadratic_sd,cBracket_sd]
/-- Explicitly read the nonlinear two-form residual in the
three genuine independent self-dual components; the commutator
couplings are not postulated scalar cross-product coefficients. -/
def threeResidual(A:One N)(b:Three N)(C:M N):Three N:=
 ![curvaturePlus A 0+bracket (b 1) (b 2)-((Real.sqrt 2:ℂ)⁻¹) • bracket (b 0) C,
 curvaturePlus A 1+bracket (b 2) (b 0)-((Real.sqrt 2:ℂ)⁻¹) • bracket (b 1) C,
 curvaturePlus A 2+bracket (b 0) (b 1)-((Real.sqrt 2:ℂ)⁻¹) • bracket (b 2) C]
theorem true_components(A:One N)(b:Three N)(C:M N):
 second A b C=sdThree (threeResidual A b C):=by
 have E:∃!x:Three N,sdThree x=second A b C:=(sdThree_exact _).mp (second_selfdual A b C)
 obtain ⟨x,h,_⟩:=E
 have h3:x=threeResidual A b C:=by
  funext i
  fin_cases i
  · have H:=congrFun h 0
    simp [sdThree,second,slots,quadratic_actual,cBracket_actual,Bmat,cycB,
       row,col,threeResidual] at H ⊢
    rw [H,two_mul,←two_smul ℂ,smul_smul]
    norm_num
  · have H:=congrFun h 1
    simp [sdThree,second,slots,quadratic_actual,cBracket_actual,Bmat,cycB,
       row,col,threeResidual] at H ⊢
    rw [H,two_mul,←two_smul ℂ,smul_smul]
    norm_num
  · have H:=congrFun h 2
    simp [sdThree,second,slots,quadratic_actual,cBracket_actual,Bmat,cycB,
       row,col,threeResidual] at H ⊢
    rw [H,two_mul,←two_smul ℂ,smul_smul]
    norm_num
 rw [←h, h3]
theorem actual_ASD_branch(A:One N):equations A 0 0↔curvaturePlus A=0:=by
 have b:∀i j,Bmat (0:Three N) i j=0:=by
  intro i j;fin_cases i <;>fin_cases j <;>simp [Bmat]
 have q:bQuadratic (0:Three N)=0:=by funext i j;simp [bQuadratic,b,bracket]
 have c:cBracket (0:Three N) 0=0:=by funext i j;simp [cBracket,b,bracket]
 have d:∀i,divB A 0 i=0:=by intro i;simp [divB,b,cov,map_zero,bracket]
 have z:slots (0:Ix→Ix→M N)=0:=rfl
 simp [equations,first,second,q,c,d,z,cov,map_zero,bracket]
#print axioms second_selfdual
#print axioms true_components
#print axioms actual_ASD_branch
end AdS5CFT4.SUSY.VafaWitten
