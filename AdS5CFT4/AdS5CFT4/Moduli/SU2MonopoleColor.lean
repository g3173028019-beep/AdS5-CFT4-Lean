import AdS5CFT4.SUSY.Lorentz
import AdS5CFT4.Moduli.D3BornInfeldLegendre
/-! Real Hermitian SU(2) color basis, T_a=σ_a/2 using the actual
already checked Pauli map, with the physical −i commutator convention.
This is a single adjoint scalar in N=4 SYM; the other five vanish so
the quartic scalar potential vanishes identically, not a separate
Higgs potential inserted by hand. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real Matrix
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross path)
open AdS5CFT4.SUSY (Bispinor pauli)

def colour(v:Vec):Bispinor:=(1/2:ℂ)•pauli ⟨0,v 0,v 1,v 2⟩
theorem colour_real(v:Vec):(colour v)ᴴ=colour v:=by
  ext i j;fin_cases i<;>fin_cases j<;>simp [colour,pauli,Matrix.conjTranspose_apply,Matrix.smul_apply,Complex.conj_I]<;>ring
theorem colour_traceless(v:Vec):Matrix.trace (colour v)=0:=by
  simp [colour,pauli,Matrix.trace,Fin.sum_univ_two,Matrix.smul_apply]
theorem actual_colour_bracket(a b:Vec):
    (-Complex.I)•(colour a*colour b-colour b*colour a)=colour (cross a b):=by
  ext i j;fin_cases i<;>fin_cases j<;>apply Complex.ext<;>
    norm_num [colour,pauli,cross,Matrix.mul_apply,Matrix.smul_apply,Matrix.sub_apply,
      Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]<;>ring
theorem actual_colour_norm(a b:Vec):
    2*Matrix.trace (colour a*colour b)=(dot a b:ℂ):=by
  apply Complex.ext <;>
    norm_num [colour,pauli,dot,Matrix.trace,Matrix.mul_apply,Matrix.smul_apply,
      Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]<;>ring

def δ(i a:Fin 3):ℝ:=if i=a then 1 else 0
def basis(i:Fin 3):Vec:=δ i
def coordinate(x:Vec)(i:Fin 3)(t:ℝ):Vec:=path x (basis i) t
def radius(x:Vec):ℝ:=sqrt (AdS5CFT4.Moduli.D3BornInfeld.sq x)
def normal(x:Vec):Vec:=fun a=>x a/radius x
theorem coordinate_zero(x:Vec)(i:Fin 3):coordinate x i 0=x:=by funext a;simp [coordinate,path]
theorem radius_pos {x:Vec}(h:x≠0):0<radius x:=
  sqrt_pos.mpr (AdS5CFT4.Moduli.D3BornInfeld.sq_positive h)
theorem normalized {x:Vec}(h:x≠0):AdS5CFT4.Moduli.D3BornInfeld.sq (normal x)=1:=by
  have p:=radius_pos h
  have s:radius x^2=AdS5CFT4.Moduli.D3BornInfeld.sq x:=sq_sqrt (AdS5CFT4.Moduli.D3BornInfeld.sq_nonnegative x)
  let r:=radius x
  change AdS5CFT4.Moduli.D3BornInfeld.sq (fun i=>x i/r)=1
  calc
    _=AdS5CFT4.Moduli.D3BornInfeld.sq x/r^2:=by
      simp only [AdS5CFT4.Moduli.D3BornInfeld.sq,dot]
      ring
    _=1:=by rw [←s];exact div_self (pow_ne_zero _ p.ne')

theorem radius_poly(x:Vec)(i:Fin 3)(t:ℝ):
    AdS5CFT4.Moduli.D3BornInfeld.sq (coordinate x i t)=AdS5CFT4.Moduli.D3BornInfeld.sq x+2*x i*t+t^2:=by
  fin_cases i<;>norm_num [AdS5CFT4.Moduli.D3BornInfeld.sq,dot,coordinate,path,basis,δ]<;>ring

theorem coordinate_jet(x:Vec)(i a:Fin 3):
    HasDerivAt (fun t=>coordinate x i t a) (δ i a) 0:=by
  simpa [coordinate,path,basis] using ((hasDerivAt_id (0:ℝ)).mul_const (δ i a)).const_add (x a)
theorem actual_radius_jet {x:Vec}(hp:x≠0)(i:Fin 3):
    HasDerivAt (fun t=>radius (coordinate x i t)) (normal x i) 0:=by
  have p:=AdS5CFT4.Moduli.D3BornInfeld.sq_positive hp
  have J:HasDerivAt (fun t:ℝ=>AdS5CFT4.Moduli.D3BornInfeld.sq x+2*x i*t+t^2) (2*x i) 0:=by
    have d:=((hasDerivAt_id (0:ℝ)).const_mul (2*x i)).const_add (AdS5CFT4.Moduli.D3BornInfeld.sq x)
    convert (d.add (hasDerivAt_pow 2 (0:ℝ))) using 1
    · funext t;rfl
    · simp
  have eq:(fun t=>sqrt (AdS5CFT4.Moduli.D3BornInfeld.sq (coordinate x i t)))=fun t=>sqrt (AdS5CFT4.Moduli.D3BornInfeld.sq x+2*x i*t+t^2):=by funext t;rw [radius_poly]
  unfold radius normal
  rw [eq]
  apply (J.sqrt (by simpa using p.ne')).congr_deriv
  simp [radius]
  ring

theorem actual_normal_jet {x:Vec}(hp:x≠0)(i a:Fin 3):
    HasDerivAt (fun t=>normal (coordinate x i t) a)
      ((δ i a-normal x i*normal x a)/radius x) 0:=by
  have rp:=radius_pos hp
  have d:radius (coordinate x i 0)≠0:=by rw [coordinate_zero];exact rp.ne'
  apply ((coordinate_jet x i a).div (actual_radius_jet hp i) d).congr_deriv
  rw [coordinate_zero]
  unfold normal
  field_simp [rp.ne']
#print axioms actual_colour_bracket
#print axioms actual_colour_norm
#print axioms actual_radius_jet
#print axioms actual_normal_jet
end AdS5CFT4.Moduli.SU2Monopole
