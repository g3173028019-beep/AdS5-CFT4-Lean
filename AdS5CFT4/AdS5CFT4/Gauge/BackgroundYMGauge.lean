import AdS5CFT4.Gauge.Variation
/-! Background-field Feynman gauge, pure gauge background (all scalar and
fermion backgrounds vanish). The original connection and matrix trace are
used with the compact anti-Hermitian convention. No commutative curvature
or constant field condition. All derivative-valued boundary terms remain
explicit; determinant quantization is a separate physical input. -/
namespace AdS5CFT4.Gauge.Background
open Matrix
variable {R:Type*}[CommRing R]{N:ℕ}
variable (p:Chart R)(B a:Connection N R)
local notation "D" => cov p B
local notation "F" => curv p B

def linCurv (μ ν:Space):Colour N R:=D μ (a ν)-D ν (a μ)
def shift (t:R):Connection N R:=fun μ=>B μ+t • a μ
theorem original_curvature (t:R)(ht:∀μ,p.partialD μ t=0)(μ ν:Space):
    curv p (shift B a t) μ ν=F μ ν+t • (linCurv p B a μ ν+t • bracket (a μ) (a ν)):=by
  simp only [curv,shift,linCurv,cov,bracket,map_add,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_sub,smul_smul]
  have H(i:Space)(X:Colour N R):entryD p i (t • X)=t • entryD p i X:=by
    ext u v;change p.partialD i (t*X u v)=t*p.partialD i (X u v)
    simp [p.leibniz,ht]
  simp_rw [H]
  abel

theorem density_expansion (t:R)(ht:∀μ,p.partialD μ t=0)(μ ν:Space):
    pair (curv p (shift B a t) μ ν) (curv p (shift B a t) μ ν)=
      pair (F μ ν) (F μ ν)+2*t*pair (F μ ν) (linCurv p B a μ ν)+
      t^2*(2*pair (F μ ν) (bracket (a μ) (a ν))+
        pair (linCurv p B a μ ν+t • bracket (a μ) (a ν))
          (linCurv p B a μ ν+t • bracket (a μ) (a ν))):=by
  rw [original_curvature p B a t ht]
  simp only [pair_add_left,pair_add_right,pair_smul_left,pair_smul_right]
  rw [pair_symm (linCurv p B a μ ν) (F μ ν),pair_symm (bracket (a μ) (a ν)) (F μ ν),
    pair_symm (bracket (a μ) (a ν)) (linCurv p B a μ ν)]
  ring

theorem product_rule (μ:Space)(X Y:Colour N R):
    p.partialD μ (pair X Y)=pair (D μ X) Y+pair X (D μ Y):=
  trace_product_rule p (pack B (fun _=>0)) (.inl μ) X Y

theorem curv_pair (μ ν:Space):
    pair (F μ ν) (bracket (a μ) (a ν))=pair (a ν) (bracket (F μ ν) (a μ)):=by
  have H:=pair_bracket_invariant (a μ) (F μ ν) (a ν)
  have E:bracket (a μ) (F μ ν)= -(bracket (F μ ν) (a μ)):=by unfold bracket;abel
  rw [E,pair_neg_left,pair_symm (bracket (F μ ν) (a μ)) (a ν)] at H
  exact (eq_of_neg_add_eq_zero H).symm

def divTerm (μ ν:Space):R:=
    -(p.partialD μ (pair (a ν) (D μ (a ν))))+p.partialD μ (pair (a ν) (D ν (a μ)))-
      p.partialD ν (pair (a ν) (D μ (a μ)))
/-- The exact local background Hessian after adding the background divergence
square: the vector endomorphism is `2 ad(Fνμ)`. -/
theorem local_hessian (μ ν:Space):
    -(pair (D μ (a ν)) (D μ (a ν))-pair (D μ (a ν)) (D ν (a μ))+
      pair (D ν (a ν)) (D μ (a μ))+pair (F μ ν) (bracket (a μ) (a ν)))=
    pair (a ν) (D μ (D μ (a ν))-2 • bracket (F μ ν) (a μ))+divTerm p B a μ ν:=by
  have C:=curvature_on_adjoint p B μ ν (a μ)
  have H:=pair_sub_right (a ν) (D μ (D ν (a μ))) (D ν (D μ (a μ)))
  rw [C] at H
  unfold divTerm
  rw [product_rule p B,product_rule p B,product_rule p B,curv_pair,pair_sub_right,two_smul,pair_add_right]
  rw [H];abel

def divergence (a:Connection N R):Colour N R:=∑μ, D μ (a μ)
/-- Ghost operator from the actual infinitesimal gauge direction `δaμ=Dμω`. -/
theorem ghost_operator (ω:Colour N R):
    divergence p B (fun μ=>D μ ω)=∑μ,D μ (D μ ω):=rfl
#print axioms density_expansion
#print axioms local_hessian
#print axioms ghost_operator
end AdS5CFT4.Gauge.Background
