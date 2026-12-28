import AdS5CFT4.Gauge.STUIncoherentDrude
import AdS5CFT4.Gauge.STUDiffusionOperator
/-! Full three-charge Landau diffusion at fixed energy density, using
the actual unprojected symmetric regular DC matrix and independently
derived thermodynamic inverse susceptibility. The constitutive law is
the selected linear hydrodynamic approximation; this is not a bulk
longitudinal master-equation existence result. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators
def applyReg(Q:Charge)(G h:ℝ)(a:Vec):Vec:=fun i=>∑j:Fin 3,regular Q G h i j*a j
def susceptibility(Q:Charge)(G h:ℝ)(a:Vec):Vec:=
  STUDC.chargeSusceptibility (common 1 G) (entropy0 Q h) (STUDC.ratio Q h) a
def diffusion(Q:Charge)(G h:ℝ)(a:Vec):Vec:=
  fun i=>Temp Q 1 h*applyReg Q G h (susceptibility Q G h a) i
theorem conductivity_positive {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(T:0<Temp Q 1 h)(a:Vec)(an:a≠0):
    0<STUDC.dot a (applyReg Q G h a):=by
  unfold STUDC.dot applyReg
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [absorption_is_matrix]
  exact absorption_positive gp hp qp T a an
theorem full_real_diffusion_positive {Q:Charge}{G h ell:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(T:0<Temp Q 1 h)
    (stab:(STUDC.ratio Q h 0)^2<2 ∧ (STUDC.ratio Q h 0)^2+(STUDC.ratio Q h 1)^2<2 ∧
      0<detPolynomial (fun i=>(STUDC.ratio Q h i)^2))
    (a:Vec)(an:a≠0)(eig:diffusion Q G h a=fun i=>ell*a i):0<ell:=by
  let b:=susceptibility Q G h a
  have bp:0<STUDC.dot b a:=by
    rw [STUDC.dot_comm]
    exact STUDC.susceptibility_positive (by unfold common;positivity)
      (by unfold entropy0;positivity [Ppos hp qp])
      (STUDC.tempFactor_pos (by norm_num:0<(1:ℝ)) hp qp T) stab a an
  have bn:b≠0:=by
    intro B
    rw [B] at bp
    simp [STUDC.dot] at bp
  have c:=conductivity_positive gp hp qp T b bn
  have H:STUDC.dot b (diffusion Q G h a)=Temp Q 1 h*STUDC.dot b (applyReg Q G h b):=by
    unfold STUDC.dot diffusion
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [b]
    ring
  rw [eig] at H
  have E:STUDC.dot b (fun i=>ell*a i)=ell*STUDC.dot b a:=by
    unfold STUDC.dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E] at H
  exact (mul_pos_iff_of_pos_right bp).mp (H.symm ▸ mul_pos T c)
#print axioms conductivity_positive
#print axioms full_real_diffusion_positive
end AdS5CFT4.Gauge.STUIncoherent
