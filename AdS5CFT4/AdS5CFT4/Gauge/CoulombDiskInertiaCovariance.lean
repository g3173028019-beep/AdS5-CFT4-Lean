import AdS5CFT4.Gauge.CoulombDiskInertiaColor
import AdS5CFT4.Gauge.CoulombDiskInertiaMeasure
/-! The actual Cartesian plane distribution gives the full covariance
matrix in six physical transverse coordinates. A finite rooted R
generator Gram matrix is diagonal in the ordered-plane basis when
its actual empirical covariance equals this measured covariance.
The convergence statement uses measured empirical second moments,
rather than assigning exact continuous geometry to a finite stack. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskInertia
open Matrix Finset Real Set Filter
open AdS5CFT4.Moduli (Positions)
open AdS5CFT4.Moduli.CoulombR
open AdS5CFT4.Gauge.SO6 (plane)
open scoped Topology
def embedDisk (z:ℝ×ℝ)(i:Fin 6):ℝ:=if i=0 then z.1 else if i=1 then z.2 else 0
theorem measured_covariance {a:ℝ}(ha:0<a)(i j:Fin 6):
    mean a (fun z=>embedDisk z i*embedDisk z j)=if i=j then diskMoment a i else 0:=by
  obtain ⟨A,B,C⟩:=actual_mean_second ha
  fin_cases i <;>fin_cases j <;>simp [embedDisk,diskMoment,pow_two] at * <;>
    first | exact A | exact B | exact C | simpa [mul_comm] using C | simp [mean]
def colorCov {N:ℕ}(Y:Positions N)(i j:Fin 6):ℝ:=∑b,Y b i*Y b j
theorem actual_pair_gram(i j h l:Fin 6)(ij:i≠j)(hl:h≠l)(u:Fin 6→ℝ):
    (∑r,(plane i j 1).mulVec u r*(plane h l 1).mulVec u r)=
      (if i=h then u j*u l else 0)-(if i=l then u j*u h else 0)-
      (if j=h then u i*u l else 0)+(if j=l then u i*u h else 0):=by
  have E(r:Fin 6): (plane i j 1).mulVec u r*(plane h l 1).mulVec u r=
      ((if r=i then u j else 0)*(if r=h then u l else 0))-
      ((if r=i then u j else 0)*(if r=l then u h else 0))-
      ((if r=j then u i else 0)*(if r=h then u l else 0))+
      ((if r=j then u i else 0)*(if r=l then u h else 0)):=by
    rw [actual_plane_action i j r ij,actual_plane_action h l r hl]
    ring
  have Q(a b:Fin 6)(c d:ℝ):
      (∑r:Fin 6,(if r=a then c else 0)*(if r=b then d else 0))=
        if a=b then c*d else 0:=by
    rw [show (fun r:Fin 6=>(if r=a then c else 0)*(if r=b then d else 0))=
         (fun r=>if r=a then (if r=b then c*d else 0) else 0) by
      funext r;split_ifs <;>ring]
    simp
  simp_rw [E,Finset.sum_add_distrib,Finset.sum_sub_distrib,Q]
theorem actual_distinct_plane_orthog {N:ℕ}(g α a:ℝ)(Y:Positions N)
    (covariance:∀i j,colorCov Y i j=if i=j then (N:ℝ)*diskMoment a i else 0)
    (i j h l:Fin 6)(ij:i<j)(hl:h<l)(distinct:(i,j)≠(h,l)):
    inertia g (eigenvalues α Y) (plane i j 1) (plane h l 1)=0:=by
  unfold inertia contraction action
  simp_rw [actual_pair_gram i j h l ij.ne hl.ne,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have S(a b:Fin 6):
      (∑r:Fin N,eigenvalues α Y r a*eigenvalues α Y r b)=colorCov Y a b/positionScale α^2:=by
    unfold eigenvalues colorCov
    simp_rw [div_mul_div_comm,←pow_two,Finset.sum_div]
  simp_rw [Finset.sum_ite_irrel,S,covariance]
  by_cases ih:i=h <;>by_cases il:i=l <;>by_cases jh:j=h <;>by_cases jl:j=l
  all_goals first | (exfalso;apply distinct;exact Prod.ext ih jl) |
    (exfalso;omega) | (simp [ih,il,jh,jl])
theorem actual_empirical_inertia_limit {g α a:ℝ}(ha:0<a)(Y:(n:ℕ)→Positions (n+1))
    (moment:∀i,Tendsto (fun n=>colorMoment (Y n) i/(n+1:ℝ)) atTop
      (𝓝 (mean a (fun z=>embedDisk z i^2))))
    (i j:Fin 6)(ij:i≠j):
    Tendsto (fun n=>inertia g (eigenvalues α (Y n)) (plane i j 1) (plane i j 1)/(n+1:ℝ)) atTop
      (𝓝 ((diskMoment a i+diskMoment a j)/(g^2*positionScale α^2))) :=by
  have A(t:Fin 6):mean a (fun z=>embedDisk z t^2)=diskMoment a t:=by
    simpa [pow_two] using measured_covariance ha t t
  have I:=moment i
  have J:=moment j
  rw [A i] at I
  rw [A j] at J
  have C: Tendsto (fun n=>(colorMoment (Y n) i/(n+1:ℝ)+colorMoment (Y n) j/(n+1:ℝ))/
       (g^2*positionScale α^2)) atTop (𝓝 ((diskMoment a i+diskMoment a j)/(g^2*positionScale α^2))):=
    ((I.add J).div_const _)
  apply C.congr
  intro n
  rw [actual_plane_inertia g α (Y n) i j ij]
  ring
#print axioms measured_covariance
#print axioms actual_pair_gram
#print axioms actual_distinct_plane_orthog
#print axioms actual_empirical_inertia_limit
end AdS5CFT4.Gauge.CoulombDiskInertia
