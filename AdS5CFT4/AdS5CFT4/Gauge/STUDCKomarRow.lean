import AdS5CFT4.Gauge.STUDCKomarCompat
import AdS5CFT4.Gauge.STUDCMetric
import AdS5CFT4.Gauge.IIBLinearMetricInverse
/-! Genuine stationary homogeneous raised/lowered radial-spatial
Ricci constraint R^r_y=0, using the actual Killing exterior derivative
and the independent inverse metric derivative. Only ordinary radial
metric/connection jets and translation symmetry are required. This
does not assume an Einstein matter equation or a vanishing total force. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open Matrix
open scoped BigOperators
open AdS5CFT4.Gauge.VectorKomar
open AdS5CFT4.Gauge.MagneticShear.Connection
open AdS5CFT4.Gauge.IIBLinear (EntryJet actual_inverse_derivative)

def stationaryPart(H:Mat)(a:Ix):Metric Ix:=fun i j=>if a=1 then H i j else 0
def stationaryConn(g H:Mat):Conn Ix:=levi g (stationaryPart H)
def stationaryConnPart(Cd:Conn Ix)(a:Ix):Conn Ix:=fun i j k=>if a=1 then Cd i j k else 0

theorem stationary_part_symm {H:Mat}(h:Hᵀ=H):
    ∀a i j,stationaryPart H a i j=stationaryPart H a j i:=by
  intro a i j
  have E:H i j=H j i:=congrFun (congrFun h j) i
  simp [stationaryPart,E]
theorem stationary_part_kill(H:Mat)(i j:Ix):stationaryPart H 2 i j=0:=by simp [stationaryPart]
theorem stationary_mixed_zero(g H:Mat)(h:Hᵀ=H):
    mixed g (stationaryConn g H) 2 1 1=0:=by
  have A:=actual_raised g (stationaryPart H) (2:Ix) 1 1
    (stationary_part_symm h) (stationary_part_kill H)
  have B:=curl_skew g (stationaryPart H) (2:Ix) 1 1
  unfold stationaryConn
  linarith

theorem stationary_inverse_coord {g H:Mat}(gs:gᵀ=g)(hs:Hᵀ=H)(a b j:Ix):
    dInv g (stationaryConn g H) a b j=if a=1 then (-(g*H*g)) b j else 0:=by
  have S:∀i j,g i j=g j i:=fun i j=>congrFun (congrFun gs j) i
  unfold stationaryConn
  rw [actual_inverse_compatibility g (stationaryPart H) S (stationary_part_symm hs) a b j]
  by_cases h:a=1
  · have T:∀k l,H k l=H l k:=fun k l=>congrFun (congrFun hs l) k
    simp only [h,ite_true,stationaryPart,Matrix.neg_apply,Matrix.mul_apply,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [T l k]
  · simp [h,stationaryPart]
theorem stationary_trace_coord {g H:Mat}(gs:gᵀ=g)(hs:Hᵀ=H)(a:Ix)(ha:a≠1):
    tr (stationaryConn g H) a=0:=by
  have S:∀i j,g i j=g j i:=fun i j=>congrFun (congrFun gs j) i
  unfold stationaryConn
  rw [connection_trace g (stationaryPart H) S (stationary_part_symm hs)]
  simp [stationaryPart,ha]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 700000 in
/-- Actual mixed Ricci row of the stationary homogeneous geometry.
The connection derivative is supplied as an ordinary radial jet
of the original Levi-Civita formula. For a smooth actual metric
this is the usual second-coordinate-derivative data, not a field
equation. Translation invariance fixes every non-radial derivative. -/
theorem stationary_Ricci_row_zero {G H:ℝ→Mat}{Cd:Conn Ix}{r:ℝ}
    (gs:∀u,(G u)ᵀ=G u)(hs:∀u,(H u)ᵀ=H u)
    (gn:(G r).det≠0)(hG:EntryJet G (H r) r)
    (hC:∀i j k,HasDerivAt (fun u=>stationaryConn (G u)⁻¹ (H u) i j k) (Cd i j k) r):
    (∑j:Ix,((G r)⁻¹) 1 j*
      ricci (stationaryConn (G r)⁻¹ (H r)) (stationaryConnPart Cd) 2 j)=0:=by
  let g:Mat:=(G r)⁻¹
  let H0:=H r
  let C:=stationaryConn g H0
  let D:=stationaryConnPart Cd
  have gsym:gᵀ=g:=by dsimp [g];rw [Matrix.transpose_nonsing_inv,gs r]
  have Hsym:H0ᵀ=H0:=hs r
  have invJet:EntryJet (fun u=>(G u)⁻¹) (-(g*H0*g)) r:=
    actual_inverse_derivative (ι:=Ix) (A:=G) (D:=H r) (x:=r) hG gn
  have Mzero(u:ℝ):mixed (G u)⁻¹ (stationaryConn (G u)⁻¹ (H u)) 2 1 1=0:=
    stationary_mixed_zero _ _ (hs u)
  have P:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j:Ix=>fun _=>
    (invJet 1 j).fun_mul (hC 1 j 2))
  have E:(fun u=>∑j:Ix,((G u)⁻¹) 1 j*stationaryConn (G u)⁻¹ (H u) 1 j 2)=fun _=>0:=by
    funext u
    exact Mzero u
  rw [E] at P
  have J:∑j:Ix,((-(g*H0*g)) 1 j*C 1 j 2+g 1 j*Cd 1 j 2)=0:=by
    have K:=P.deriv
    rw [deriv_const] at K
    exact K.symm
  have divzero:divergence g C D 2 1=0:=by
    have term(a:Ix):
        (∑j:Ix,((dInv g C a 1 j+tr C a*g 1 j)*C a j 2+g 1 j*D a a j 2))=0:=by
      by_cases a1:a=1
      · subst a
        have F(j:Ix):dInv g C 1 1 j=(-(g*H0*g)) 1 j:=by
          exact (stationary_inverse_coord gsym Hsym 1 1 j).trans (by simp)
        have U(j:Ix):D 1 1 j 2=Cd 1 j 2:=by simp [D,stationaryConnPart]
        simp_rw [F,U]
        have V:(∑j:Ix,(((-(g*H0*g)) 1 j+tr C 1*g 1 j)*C 1 j 2+g 1 j*Cd 1 j 2))=
            (∑j:Ix,((-(g*H0*g)) 1 j*C 1 j 2+g 1 j*Cd 1 j 2))+tr C 1*mixed g C 2 1 1:=by
          unfold mixed
          rw [Finset.mul_sum,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [V,J,stationary_mixed_zero g H0 Hsym,mul_zero,add_zero]
      · have F(j:Ix):dInv g C a 1 j=0:=by
          exact (stationary_inverse_coord gsym Hsym a 1 j).trans (by simp [a1])
        have U(j:Ix):D a a j 2=0:=by simp [D,stationaryConnPart,a1]
        simp_rw [F,U,stationary_trace_coord gsym Hsym a a1]
        simp
    unfold divergence
    simp_rw [term]
    simp
  have E:=from_metric_jets g (stationaryPart H0) D (2:Ix) 1
    (stationary_part_symm Hsym) (stationary_part_kill H0)
  change divergence g C D 2 1= -2*∑j:Ix,g 1 j*ricci C D 2 j at E
  rw [divzero] at E
  change (∑j:Ix,g 1 j*ricci C D 2 j)=0
  linarith
#print axioms stationary_inverse_coord
#print axioms stationary_Ricci_row_zero
end AdS5CFT4.Gauge.STUDC
