import AdS5CFT4.Gauge.KKNonAbelianFrame
/-! Fixed-radius round-S5 connection metric, O'Neill curvature
contraction in a local orthonormal external frame (εμ=±1 for
Lorentzian or Euclidean). The actual horizontal/vertical
Koszul coefficient is half the measured vertical bracket.
The standard pseudo-Riemannian submersion sectional-curvature
identities for totally geodesic fibres are explicit geometric
inputs here; their full abstract manifold proof is not repeated.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def horizontalKoszul(B:Base→Conn)(L:ℝ)(x:Base)(y:Vec)(V:T→Vec)(μ ν:X)(i:T):ℝ:=
    L*dot (V i) (liftedBracket B x y μ ν)
def Acomponent(B:Conn)(D:X→Conn)(L:ℝ)(y:Vec)(V:T→Vec)(μ ν:X)(i:T):ℝ:=
    -L/2*dot (V i) (action (curvature B D μ ν) y)

theorem actual_Koszul_A {B:Base→Conn}{D:X→Conn}{x:Base}(j:xJet B D x)
    (L:ℝ)(y:Vec)(V:T→Vec)(μ ν:X)(i:T):
    horizontalKoszul B L x y V μ ν i/2=Acomponent (B x) D L y V μ ν i:=by
  have E:liftedBracket B x y μ ν= -action (curvature (B x) D μ ν) y:=by
    funext a
    exact actual_nonabelian_bracket j y μ ν a
  unfold horizontalKoszul Acomponent
  rw [E]
  unfold dot
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  ring

theorem actual_A_norm(B:Conn)(D:X→Conn)(L:ℝ)(y:Vec)(V:T→Vec)
    (hf:orthFrame y V)(hb:∀μ,skew (B μ))(hd:∀μ ν,skew (D μ ν))(μ ν:X):
    (∑i:T,(Acomponent B D L y V μ ν i)^2)=
      L^2/4*dot (action (curvature B D μ ν) y) (action (curvature B D μ ν) y):=by
  have J:=actual_tangent_Parseval y V hf (action (curvature B D μ ν) y)
    (generator_tangent _ (curvature_skew B D hb hd μ ν) y)
  unfold Acomponent
  have E:(∑i:T,(-L/2*dot (V i) (action (curvature B D μ ν) y))^2)=
      L^2/4*(∑i:T,(dot (V i) (action (curvature B D μ ν) y))^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E,J]

/-- Actual signed curvature scalar trace in an adapted frame:
horizontal, vertical and two mixed orderings. -/
def scalarCurvature(ε:X→ℝ)(Rh:X→X→ℝ)(Rv:T→T→ℝ)(Rm:X→T→ℝ):ℝ:=
    (∑μ:X,∑ν:X,ε μ*ε ν*Rh μ ν)+(∑i:T,∑j:T,Rv i j)+2*(∑μ:X,∑i:T,ε μ*Rm μ i)

def curvatureEnergy(B:Conn)(D:X→Conn)(ε:X→ℝ)(y:Vec):ℝ:=
    ∑μ:X,∑ν:X,ε μ*ε ν*dot (action (curvature B D μ ν) y) (action (curvature B D μ ν) y)

/-- Signed scalar O'Neill contraction for this exact metric frame.
The sectional inputs are the standard horizontal, vertical, mixed
identities applied to the true totally geodesic invariant fibre;
the A-coefficient is independently measured above. In the mixed
identity the horizontal norm contains the signature ε. -/
theorem actual_scalar_reduction(B:Conn)(D:X→Conn)(L:ℝ)(ε:X→ℝ)(y:Vec)(V:T→Vec)
    (hf:orthFrame y V)(hb:∀μ,skew (B μ))(hd:∀μ ν,skew (D μ ν))
    (Rh Rbase:X→X→ℝ)(Rv Rfibre:T→T→ℝ)(Rm:X→T→ℝ)
    (horizontalONeill:∀μ ν,Rh μ ν=Rbase μ ν-3*(∑i:T,Acomponent B D L y V μ ν i^2))
    (verticalONeill:∀i j,Rv i j=Rfibre i j)
    (mixedONeill:∀μ i,Rm μ i=∑ν:X,ε ν*Acomponent B D L y V μ ν i^2):
    scalarCurvature ε Rh Rv Rm=(∑μ:X,∑ν:X,ε μ*ε ν*Rbase μ ν)+
      (∑i:T,∑j:T,Rfibre i j)-L^2/4*curvatureEnergy B D ε y:=by
  let A:=fun μ ν=>∑i:T,Acomponent B D L y V μ ν i^2
  have H:(∑μ:X,∑ν:X,ε μ*ε ν*Rh μ ν)=
      (∑μ:X,∑ν:X,ε μ*ε ν*Rbase μ ν)-3*(∑μ:X,∑ν:X,ε μ*ε ν*A μ ν):=by
    simp_rw [horizontalONeill]
    change (∑μ:X,∑ν:X,ε μ*ε ν*(Rbase μ ν-3*A μ ν))=_
    have P (μ ν:X):ε μ*ε ν*(Rbase μ ν-3*A μ ν)=
      ε μ*ε ν*Rbase μ ν-3*(ε μ*ε ν*A μ ν):=by ring
    simp_rw [P,Finset.sum_sub_distrib,←Finset.mul_sum]
  have M:(∑μ:X,∑i:T,ε μ*Rm μ i)=∑μ:X,∑ν:X,ε μ*ε ν*A μ ν:=by
    simp_rw [mixedONeill,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ν _
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have C:(∑μ:X,∑ν:X,ε μ*ε ν*A μ ν)=L^2/4*curvatureEnergy B D ε y:=by
    unfold curvatureEnergy
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ν _
    unfold A
    rw [actual_A_norm B D L y V hf hb hd]
    ring
  unfold scalarCurvature
  simp_rw [verticalONeill]
  rw [H,M,C]
  ring
#print axioms actual_Koszul_A
#print axioms actual_A_norm
#print axioms actual_scalar_reduction
end AdS5CFT4.Gauge.KKNonAbelian
