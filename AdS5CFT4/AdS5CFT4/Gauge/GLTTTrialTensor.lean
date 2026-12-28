import AdS5CFT4.Moduli.D3EuclideanRicci
/-! A real, smooth-at-the-bolt candidate Euclidean TT tensor
for Schwarzschild-AdS5. Reuse the original noncoordinate S³
connection, not a thermodynamic ansatz. Mixed diagonal h^a_b
has identical time/radial eigenvalues (so smooth in the two-plane),
and equal angular eigenvalues. Transversality fixes r^-5.
We prove the actual divergence and positive norm locally. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTT
open Real Filter Set
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped Topology
def psi(H r:ℝ):ℝ:=H^5/r^5
def jet(H r:ℝ):ℝ:= -5*psi H r/r
def eig(p:ℝ):Ix→ℝ
  | v | r=>p
  | x _=> -2*p/3
def mixedH(H u:ℝ)(a b:Ix):ℝ:=if a=b then eig (psi H u) a else 0

theorem psi_jet(H:ℝ){u:ℝ}(up:0<u):HasDerivAt (psi H) (jet H u) u:=by
  unfold jet psi
  apply ((hasDerivAt_const u (H^5)).div ((hasDerivAt_id' u).pow 5) (pow_ne_zero _ up.ne')).congr_deriv
  simp only [Pi.pow_apply,id_eq];field_simp [up.ne'];ring

theorem actual_trace(H u:ℝ):sum5 (fun a=>mixedH H u a a)=0:=by
  norm_num [mixedH,eig,sum5,Fin.sum_univ_three];ring

/-- Actual covariant derivative of mixed-index h, with ordinary
radial metric-frame derivative plus both connection rotations.
All components are constant on the time and round-sphere frames. -/
def nabla(f:ℝ→ℝ)(H u:ℝ)(c a b:Ix):ℝ:=
  (if c=r then deriv (fun z=>mixedH H z a b) u else 0)+
    sum5 (fun p=>staticGamma f u a c p*mixedH H u p b-staticGamma f u p c b*mixedH H u a p)
def nablaAlg(u f d p pd:ℝ)(c a b:Ix):ℝ:=
  (if c=r∧a=b then eig pd a else 0)+
    staticSym u f d a c b*(eig p b-eig p a)

theorem actual_tensor_jet(H:ℝ){u:ℝ}(up:0<u)(a b:Ix):
    deriv (fun z=>mixedH H z a b) u=if a=b then eig (jet H u) a else 0:=by
  unfold mixedH
  split_ifs with E
  · cases a <;>simp only [eig]
    · exact (psi_jet H up).deriv
    · exact (psi_jet H up).deriv
    · convert (((psi_jet H up).const_mul (-2)).div_const 3).deriv using 1 <;>ring
  · simp

theorem actual_nabla {f:ℝ→ℝ}{u d:ℝ}(up:0<u)(fp:0<f u)(F:HasDerivAt f d u)(H:ℝ)
    (c a b:Ix):nabla f H u c a b=nablaAlg u (f u) d (psi H u) (jet H u) c a b:=by
  unfold nabla nablaAlg
  simp_rw [actual_tensor_jet H up,euclidean_symbols up F fp]
  cases a <;>cases b <;>cases c <;>
    simp [mixedH,eig,sum5,Fin.sum_univ_three,staticSym,AdS4CFT3.OneLoop.Frame.eps]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals ring

def divergence(f:ℝ→ℝ)(H u:ℝ)(b:Ix):ℝ:=sum5 (fun a=>nabla f H u a a b)
theorem full_transversality {f:ℝ→ℝ}{u d:ℝ}(up:0<u)(fp:0<f u)(F:HasDerivAt f d u)(H:ℝ)(b:Ix):
    divergence f H u b=0:=by
  unfold divergence
  simp_rw [actual_nabla up fp F]
  cases b <;>simp [nablaAlg,staticSym,eig,jet,sum5,Fin.sum_univ_three,
    AdS4CFT3.OneLoop.Frame.eps]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals field_simp [up.ne'] <;>ring

def normH(H u:ℝ):ℝ:=sum5 (fun a=>(mixedH H u a a)^2)
theorem normH_exact(H u:ℝ):normH H u=10/3*(psi H u)^2:=by
  norm_num [normH,mixedH,eig,sum5,Fin.sum_univ_three];ring

#print axioms actual_trace
#print axioms actual_nabla
#print axioms full_transversality
#print axioms normH_exact
end AdS5CFT4.Gauge.GLTT
