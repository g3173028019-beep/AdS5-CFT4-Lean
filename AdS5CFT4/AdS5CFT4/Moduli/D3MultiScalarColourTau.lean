import AdS5CFT4.Moduli.D3MultiScalarThroatLimits
import AdS5CFT4.Moduli.D3ClusterColour
import AdS5CFT4.Moduli.TorusCenterChernWeil
/-! Independent finite-colour comparison for separated D3 stacks.
The already verified block stabilizer is packed into the original
fundamental colour trace. All kinetic pairs and oriented
Chern–Weil products keep the same original scalar coefficients
on every block (any finite multiplicities). This is a classical
restricted colour statement, not a quantum effective coupling proof. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.StaticScalar
open Matrix Finset Real
open scoped BigOperators
variable {K N:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin N)

theorem true_pack_trace(B:BlockMat m):(packColor (fun k=>Fin (m k)) e B).trace=∑k,(B k).trace:=by
  unfold packColor
  have H:(reindex e e (blockDiagonal' B)).trace=(blockDiagonal' B).trace:=by
    change ∑i:Fin N,blockDiagonal' B (e.symm i) (e.symm i)=∑i:BlockColor m,blockDiagonal' B i i
    exact e.symm.sum_comp (fun i:BlockColor m=>blockDiagonal' B i i)
  rw [H,trace_blockDiagonal']

theorem true_pack_pair(B C:BlockMat m):
    (packColor _ e B*packColor _ e C).trace=∑k,(B k*C k).trace:=by
  rw [←packColor_mul, true_pack_trace]

abbrev TwoForm (N:ℕ):=Fin 4→Fin 4→Color N
abbrev BlocksForm:=∀k:Fin K,TwoForm (m k)

def packed(F:BlocksForm m):TwoForm N:=fun i j=>packColor _ e (fun k=>F k i j)
def kRead {N:ℕ}(w:Fin 4→ℂ)(F:TwoForm N):ℂ:=
    ∑i:Fin 4,∑j:Fin 4,w i*w j*(F i j*F i j).trace
def θRead {N:ℕ}(F:TwoForm N):ℂ:=(TorusCenter.wedgeTop F).trace

theorem true_kinetic_blocks(w:Fin 4→ℂ)(F:BlocksForm m):
    kRead w (packed m e F)=∑k,kRead w (F k):=by
  unfold kRead packed
  simp_rw [true_pack_pair m e,mul_sum]
  have E(i:Fin 4):
      (∑j:Fin 4,∑k:Fin K,w i*w j*(F k i j*F k i j).trace)=
      ∑k:Fin K,∑j:Fin 4,w i*w j*(F k i j*F k i j).trace:=by rw [sum_comm]
  simp_rw [E]
  rw [sum_comm]

theorem true_theta_blocks(F:BlocksForm m):
    θRead (packed m e F)=∑k,θRead (F k):=by
  unfold θRead packed TorusCenter.wedgeTop
  simp_rw [Matrix.trace_add,Matrix.trace_sub,true_pack_pair m e]
  simp only [Matrix.trace_add,Matrix.trace_sub,true_pack_pair m e,sum_add_distrib,sum_sub_distrib]

def curvatureAction {N:ℕ}(cK cθ:ℂ)(w:Fin 4→ℂ)(F:TwoForm N):ℂ:=
    cK*kRead w F+cθ*θRead F

theorem same_original_coefficients(cK cθ:ℂ)(w:Fin 4→ℂ)(F:BlocksForm m):
    curvatureAction cK cθ w (packed m e F)=∑k,curvatureAction cK cθ w (F k):=by
  unfold curvatureAction
  rw [true_kinetic_blocks,true_theta_blocks,mul_sum,mul_sum,sum_add_distrib]

def symTau(g2 θ:ℝ):ℂ:=(θ/(2*π):ℝ)+(4*π/g2:ℝ)*Complex.I
def iibTau(gs χ:ℝ):ℂ:=(χ:ℂ)+(gs⁻¹:ℝ)*Complex.I

theorem actual_source_tau {gs:ℝ}(gp:0<gs)(χ:ℝ):symTau (4*π*gs) (2*π*χ)=iibTau gs χ:=by
  unfold symTau iibTau
  push_cast
  field_simp [show (gs:ℂ)≠0 from by exact_mod_cast gp.ne',show (π:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]
  <;>ring

#print axioms true_pack_pair
#print axioms true_kinetic_blocks
#print axioms true_theta_blocks
#print axioms same_original_coefficients
#print axioms actual_source_tau
end AdS5CFT4.Moduli.Multi.StaticScalar
