import AdS5CFT4.SUSY.AnalyticOddOrbit

/-! Fractional action before setting odd coordinates to zero.
The literal matrix polynomial exhibits the degree-one diagonal
terms and degree-zero/two off-diagonal terms. The odd parameters
themselves precede extraction of a formal variation: these are
ordinary associative-ring block identities, independent of any
choice of signs for placing the external odd parameters. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.AnalyticWard
theorem actual_delta_blocks {R:Type*}[Ring R]
 (x y l p a b c d α β γ δ:M2 R):
 delta (fromBlocks x l p y) (odd a α) (odd b β) (odd c γ) (odd d δ)=
 fromBlocks
   (a*p+l*δ+(l*γ*x+x*c*p))
   (b+a*y+x*d+(l*γ*l+x*c*y))
   (β+α*x+y*δ+(y*γ*x+p*c*p))
   (α*l+p*d+(y*γ*l+p*c*y)):=by
 simp [delta,odd,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add]

/-- The diagonal block trace of A+XC is odd-linear for an odd
variation. In particular, no constant multiplier can enter
at Grassmann degree d-1 in the weighted Ward term. -/
def supertrace {R:Type*}[Ring R](Y:MCell R):R:=
 (Matrix.toBlocks₁₁ Y).trace-(Matrix.toBlocks₂₂ Y).trace
theorem weight_odd {R:Type*}[Ring R](x y l p a c α γ:M2 R):
 supertrace (odd a α+fromBlocks x l p y*odd c γ)=
 (l*γ).trace-(p*c).trace:=by
 simp [supertrace,odd,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add]
#print axioms actual_delta_blocks
#print axioms weight_odd
end AdS5CFT4.SUSY.AnalyticWard
