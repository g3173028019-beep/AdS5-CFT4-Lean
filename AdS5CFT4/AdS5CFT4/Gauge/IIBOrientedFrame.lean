import AdS5CFT4.Gauge.IIBProductRicci
import AdS5CFT4.Moduli.D3IIBProduct
import AdS5CFT4.Moduli.D3RRBianchi
/-! Oriented regular frames and actual coordinate volume evaluation
for the arbitrary curved product truncation. The frame transformation
of Ricci is injective; the original coordinate five-form pulls back
to the canonical orthonormal electric/magnetic volume forms. The
factorial-normalized RR stress and Hodge test are independently
reused from Moduli, rather than redefined. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Matrix Real Filter Set
open scoped Topology BigOperators
set_option maxRecDepth 3000
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

def pull (E A:M):M:=Eᵀ*A*E
structure OrientedFrame (g h:M) where
  E:M
  orient:0<E.det
  isometry:pull E g=h

theorem pull_injective {E:M}(hn:E.det≠0):Function.Injective (pull E):=by
  have ht:Eᵀ.det≠0:=by rw [Matrix.det_transpose];exact hn
  have invt:=Matrix.nonsing_inv_mul Eᵀ (isUnit_iff_ne_zero.mpr ht)
  have invr:=Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hn)
  intro A B H
  have Q:=congrArg (fun C:M=>Eᵀ⁻¹*C*E⁻¹) H
  unfold pull at Q
  calc
    A=(Eᵀ⁻¹)*(Eᵀ*A*E)*E⁻¹:=by
      symm;calc
        _=(Eᵀ⁻¹*Eᵀ)*A*(E*E⁻¹):=by noncomm_ring
        _=A:=by rw [invt,invr,one_mul,mul_one]
    _=Eᵀ⁻¹*(Eᵀ*B*E)*E⁻¹:=Q
    _=(Eᵀ⁻¹*Eᵀ)*B*(E*E⁻¹):=by noncomm_ring
    _=B:=by rw [invt,invr,one_mul,mul_one]

theorem pull_smul(E A:M)(c:ℝ):pull E (c•A)=c•pull E A:=by
  simp only [pull,Matrix.mul_smul,Matrix.smul_mul]

theorem einstein_iff_frame {g h:M}(E:OrientedFrame g h)(R:M)(c:ℝ):
    pull E.E R=c•h ↔ R=c•g:=by
  have H:pull E.E (c•g)=c•h:=by rw [pull_smul,E.isometry]
  rw [←H]
  exact (pull_injective E.orient.ne').eq_iff

theorem flat5_det:Matrix.det (Matrix.of flat5)=(-1:ℝ):=by
  have H:Matrix.of flat5=Matrix.diagonal (fun i:I=>if i=0 then (-1:ℝ) else 1):=by
    ext i j;by_cases e:i=j <;>simp [flat5,Matrix.diagonal_apply,e]
  rw [H,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

theorem frame_volume {g h:M}(F:OrientedFrame g h)(hh:|h.det|=1):
    sqrt |g.det| * F.E.det=1:=by
  have D:=congrArg (fun A:M=>|A.det|) F.isometry
  simp only [pull,Matrix.det_mul,Matrix.det_transpose,abs_mul,hh,abs_of_pos F.orient] at D
  have H:(sqrt |g.det| * F.E.det)^2=1:=by
    rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]
    nlinarith [D]
  exact (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) F.orient.le) zero_le_one).mp (by simpa using H)

def column(E:M)(i:I):X:=fun j=>E j i
theorem actual_coord_volume_cols(E:M):
    RR.volCoord (column E)=E.det:=by
  change Eᵀ.det=E.det
  exact Matrix.det_transpose _

#print axioms frame_volume
#print axioms actual_coord_volume_cols
#print axioms einstein_iff_frame
end AdS5CFT4.Gauge.IIBProduct
