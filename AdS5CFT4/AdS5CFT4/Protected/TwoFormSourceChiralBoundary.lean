import AdS5CFT4.Protected.TwoFormSourceActualPDE
import AdS5CFT4.Protected.TwoFormSourceBoundary
/-! The chiral two-form solution of the actual first-order equation
inherits the independently derived unit distributional source and
separated original-field response. Canonical first-order on-shell
action and chiral contact terms still require a separate calculation;
no scalar/spin-two Wronskian is used to infer an operator coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real MeasureTheory Filter Topology VectorExchange MaxwellSource
open scoped Topology
def chiralLens(n:ℕ)(ε z:ℝ)(u a:E4)(i j:Idx):ℝ:=
 lens n z u a i j 0 1+ε*lens n z u a i j 2 3
lemma lens_is_chiral_solution(n:ℕ)(ε z:ℝ)(u:E4)(i j:Idx):
 chiralLens n ε z u 0 i j=chiralSource n (normC (n+2)) ε (coord z u) i.succ j.succ:=by
 unfold chiralLens chiralSource lens
 have H:coord 0 (0:E4)=0:=by ext a;cases a using Fin.cases <;>simp [coord0,coordS]
 rw [H]
 rfl
theorem chiral_separated_response(n:ℕ)(ε:ℝ){u a:E4}(ab:u≠a)(i j:Idx):
 Tendsto (fun z=>(z^n)⁻¹*chiralLens n ε z u a i j) (𝓝[>] (0:ℝ))
 (𝓝 (normC (n+2)*(bdyAnti u a i j 0 1+ε*bdyAnti u a i j 2 3)/dist u a^(2*(n+2)))):=by
 have H:=(separated_response n ab i j 0 1).add ((separated_response n ab i j 2 3).const_mul ε)
 have E:normC (n+2)*bdyAnti u a i j 0 1/dist u a^(2*(n+2))+
    ε*(normC (n+2)*bdyAnti u a i j 2 3/dist u a^(2*(n+2)))=
    normC (n+2)*(bdyAnti u a i j 0 1+ε*bdyAnti u a i j 2 3)/dist u a^(2*(n+2)):=by ring
 rw [E] at H
 apply H.congr'
 filter_upwards [] with z
 unfold chiralLens;ring
/-- The two actual source convolutions in the declared chiral source
polarization; linearity preserves the exact unit delta tensor. -/
theorem chiral_distribution(n:ℕ)(hn:0<n)(ε:ℝ)(x:E4)(i j:Idx){f:E4→ℝ}(h:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
 Tendsto (fun z=>(∫ a:E4,z^n*lens n z x a i j 0 1*f a)+
           ε*(∫ a:E4,z^n*lens n z x a i j 2 3*f a))
 (𝓝[>] (0:ℝ)) (𝓝 ((antiId i j 0 1+ε*antiId i j 2 3)*f x)):=by
 have H:=(actual_source_limit n hn x i j 0 1 h bd).add ((actual_source_limit n hn x i j 2 3 h bd).const_mul ε)
 convert H using 1 <;>ring
end AdS5CFT4.Protected.Witten.TwoFormSource
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.chiral_separated_response
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.chiral_distribution
