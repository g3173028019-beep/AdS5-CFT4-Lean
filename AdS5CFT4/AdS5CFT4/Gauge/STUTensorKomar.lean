import AdS5CFT4.Gauge.STUTensorMetric
import AdS5CFT4.Gauge.IIBLinearMetricInverse
/-! Genuine volume-weighted Killing current divergence equals the
original horizontal Einstein R^x_y row. Ordinary coordinate derivatives
of the actual metric, inverse and connection are inputs to this local
identity; the field equations have not yet been imposed. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Matrix Filter Set
open scoped Topology BigOperators
open AdS5CFT4.Gauge.VectorKomar
open AdS5CFT4.Gauge.MagneticShear.Connection
open AdS5CFT4.Gauge.IIBLinear (EntryJet actual_inverse_derivative)

def gmat(d:Jet):Mat:=metric d.f d.c d.x d.H
def dens(d:Jet):ℝ:=volume d.c d.x

theorem actual_inverse_jet {d:Jet}{line:ℝ→Jet}{a:I}(cp:0<d.c)(xp:0<d.x)
    (base:line 0=d)(near:∀ᶠ z in 𝓝 (0:ℝ),0<(line z).c ∧ 0<(line z).x)
    (G:EntryJet (fun s=>gmat (line s)) (firstJet d a) 0)(i j:I):
    HasDerivAt (fun s=>inv (line s) i j) (dInv (inv d) (conn d) a i j) 0:=by
  have gn:(gmat (line 0)).det≠0:=by rw [base,gmat,actual_det];exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ cp.ne')) (pow_ne_zero _ xp.ne')
  have J:=actual_inverse_derivative G gn i j
  have E:(gmat (line 0))⁻¹=inv d:=by rw [base,gmat,actual_inverse _ _ _ _ cp.ne' xp.ne'];rfl
  have J':HasDerivAt (fun t=>(gmat (line t))⁻¹ i j) ((-inv d*firstJet d a*inv d) i j) 0:=by simpa only [E] using J
  apply (J'.congr_of_eventuallyEq (near.mono fun t ht=>by
    change inv (line t) i j=(gmat (line t))⁻¹ i j
    have HH:(gmat (line t))⁻¹=inv (line t):=actual_inverse _ _ _ _ ht.1.ne' ht.2.ne'
    rw [HH])).congr_deriv
  rw [conn,STUDC.actual_inverse_compatibility _ _ (inv_symm d) (jet_symm d)]
  simp only [Matrix.mul_apply,Matrix.neg_apply,Finset.sum_neg_distrib,Finset.sum_mul,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro l _
  rw [jet_symm d a l k];ring

theorem original_density_divergence {d:Jet}(cp:0<d.c)(xp:0<d.x)
    (line:I→ℝ→Jet)(D:I→Conn I)
    (base:∀a,line a 0=d)
    (near:∀a,∀ᶠ z in 𝓝 (0:ℝ),0<(line a z).c ∧ 0<(line a z).x)
    (G:∀a,EntryJet (fun s=>gmat (line a s)) (firstJet d a) 0)
    (Cjet:∀a i j k,HasDerivAt (fun s=>conn (line a s) i j k) (D a i j k) 0)
    (Vjet:∀a,HasDerivAt (fun s=>dens (line a s)) (dens d*tr (conn d) a) 0):
    (∑a:I,deriv (fun s=>kRows (line a s) a) 0)=
     -2*dens d*(∑j:I,inv d 3 j*ricci (conn d) D 2 j):=by
  have rowJ(a:I):HasDerivAt (fun s=>kRows (line a s) a)
    (-2*dens d*(∑j:I,((dInv (inv d) (conn d) a 3 j+tr (conn d) a*inv d 3 j)*conn d a j 2+
      inv d 3 j*D a a j 2))) 0:=by
    have P:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j:I=>fun _=>
      (actual_inverse_jet cp xp (base a) (near a) (G a) 3 j).fun_mul (Cjet a a j 2))
    have J:=((Vjet a).fun_mul P).const_mul (-2)
    convert J using 1
    · funext s
      have E:=actual_raised (inv (line a s)) (fun x=>firstJet (line a s) x) (2:I) a 3
        (jet_symm _) (adapted _)
      unfold kRows dens conn mixed at *
      rw [←E];ring
    · simp only [base]
      simp_rw [Finset.mul_sum]
      rw [←Finset.sum_add_distrib]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro j _;ring
  simp_rw [(rowJ _).deriv]
  have E:=from_metric_jets (inv d) (fun a=>firstJet d a) D (2:I) 3 (jet_symm d) (adapted d)
  change divergence (inv d) (conn d) D 2 3= _ at E
  calc
    _=dens d*divergence (inv d) (conn d) D 2 3:=by
      unfold divergence
      rw [←mul_assoc,mul_comm (dens d) (-2),Finset.mul_sum]
    _=_:=by rw [E];unfold conn;ring

#print axioms actual_inverse_jet
#print axioms original_density_divergence
end AdS5CFT4.Gauge.STUTensor
