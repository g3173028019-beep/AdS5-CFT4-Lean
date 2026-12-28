import AdS5CFT4.Moduli.CoulombInstantonScalarIntegral
import AdS5CFT4.Moduli.SU2MonopoleColor
/-! Bind the real singular instanton color contractions to
the actual two-by-two compact SU2 generator matrices, using
the previous exact Pauli multiplication/trace identities.
The lifting coefficient is now the true color-trace kinetic
action, not a guessed scalar normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInstanton
open AdS5CFT4.Localization.BPSTConnection
open AdS4CFT3.OneLoop.Frame (eps)
open Real Matrix MeasureTheory
open scoped Matrix BigOperators
open SU2Monopole (colour actual_colour_bracket actual_colour_norm)

def compactColor(v:Color):AdS5CFT4.SUSY.Bispinor:=(-Complex.I) • colour v

theorem actual_cross_color(u v:Color):cross u v=AdS5CFT4.Moduli.D3BornInfeld.cross u v:=by
  funext a
  fin_cases a <;>norm_num [cross,AdS5CFT4.Moduli.D3BornInfeld.cross,eps,Fin.sum_univ_three] <;>ring

theorem true_compact_bracket(u v:Color):
    compactColor u*compactColor v-compactColor v*compactColor u=compactColor (cross u v):=by
  unfold compactColor
  rw [actual_cross_color,←actual_colour_bracket]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul_neg,Complex.I_mul_I,←smul_sub]

theorem true_compact_norm(v:Color):
    -(Matrix.trace (compactColor v*compactColor v)).re=scalarSq v/2:=by
  have H:=actual_colour_norm v v
  have E:AdS5CFT4.Moduli.D3BornInfeld.dot v v=scalarSq v:=by
    norm_num [AdS5CFT4.Moduli.D3BornInfeld.dot,scalarSq,Fin.sum_univ_three]
    ring
  rw [E] at H
  unfold compactColor
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul_neg,Complex.I_mul_I,Matrix.trace_smul]
  have HH:=congrArg Complex.re H
  norm_num [smul_eq_mul,Complex.mul_re] at HH ⊢
  linarith

def physicalScalarDensity(ρ g:ℝ)(v:Color)(x:Protected.Witten.E4):ℝ:=
  (∑i:Fin 4,-(Matrix.trace (compactColor (covGradient ρ v (fun j=>x j) i)*
    compactColor (covGradient ρ v (fun j=>x j) i))).re)/g^2

theorem true_matrix_density(ρ g:ℝ)(v:Color)(x:Protected.Witten.E4):
    physicalScalarDensity ρ g v x=actualKinetic ρ v x/(2*g^2):=by
  unfold physicalScalarDensity actualKinetic
  simp_rw [true_compact_norm,scalarSq,←Finset.sum_div]
  ring

theorem true_matrix_scalar_action {ρ g:ℝ}(rp:0<ρ)(gp:0<g)(v:Color):
    (∫x:Protected.Witten.E4,physicalScalarDensity ρ g v x)=2*π^2*ρ^2*scalarSq v/g^2:=by
  simp_rw [true_matrix_density]
  rw [integral_div,actual_full_kinetic rp]
  field_simp [gp.ne'] <;>ring

#print axioms true_compact_bracket
#print axioms true_compact_norm
#print axioms true_matrix_scalar_action
end AdS5CFT4.Moduli.CoulombInstanton
