import AdS5CFT4.Protected.VectorExchangeFrame
/-! # The curl of the explicit Maxwell boundary-to-bulk one-form
Coordinate form C z² (δᵢⱼ−2XᵢXⱼ/Q)/Q³; X is displacement with vertical
coordinate z and Q=|X|². We use the conformal-half-space volume factor
z⁻¹ in the densitised five-dimensional Maxwell flux. Every partial
derivative below is the real derivative along an actual coordinate segment. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MaxwellSource
open Real Filter VectorExchange
abbrev V:=VectorExchange.P
abbrev Five:=VectorExchange.I
def num (p a:V) (m i:Five):=del m i*Q p a-2*(p m-a m)*(p i-a i)
def source (C:ℝ) (a:V) (i:Five) (p:V) (m:Five):=C*(p 0)^2*num p a m i/(Q p a)^4
def curl (C:ℝ) (a:V) (i:Five) (p:V) (m n:Five):=
   dir (fun y=>source C a i y n) p m-dir (fun y=>source C a i y m) p n

def det2 (m n i:Five):=del m 0*del n i-del n 0*del m i
def mix (x:V) (m n i:Five):=x m*del n i-x n*del m i
def y0 (x:V) (m n:Five):=del m 0*x n-del n 0*x m
def numerF (p a:V) (m n i:Five):=det2 m n i*Q p a-2*(p i-a i)*y0 (p-a) m n-2*p 0*mix (p-a) m n i
def fluxDensity (C:ℝ) (a:V) (i:Five) (p:V) (m n:Five):=2*C*numerF p a m n i/(Q p a)^4

private lemma numD (p a:V) (j m i:Five): HasDerivAt (fun s=>num (seg p j s) a m i)
    (del m i*(2*(p j-a j))-2*(del m j*(p i-a i)+(p m-a m)*del i j)) 0:=by
  have B:=(((pD p j m).sub_const (a m)).mul ((pD p j i).sub_const (a i))).const_mul 2
  have H:=((qD p a j).const_mul (del m i)).sub B
  convert H using 1
  · funext s;simp only [Pi.sub_apply,Pi.mul_apply,num];ring
  · simp only [seg0] <;> ring

private lemma coordinateD {p a:V} (hz:0<p 0) (ha:a 0=0) (C:ℝ) (j m i:Five):
    dir (fun x=>source C a i x m) p j=
    C*(2*p 0*del 0 j*num p a m i+p 0^2*(del m i*(2*(p j-a j))-2*(del m j*(p i-a i)+(p m-a m)*del i j)))/(Q p a)^4-
      8*C*p 0^2*num p a m i*(p j-a j)/(Q p a)^5:=by
  have H:0<Q p a:=qpos hz ha
  have A:=((((pD p j 0).pow 2).const_mul C).mul (numD p a j m i)).div ((qD p a j).pow 4) (by simpa using pow_ne_zero 4 H.ne')
  unfold dir
  rw [show deriv (fun s=>source C a i (seg p j s) m) 0=_ from A.deriv]
  simp only [Pi.mul_apply,Pi.pow_apply,seg0];norm_num;field_simp [H.ne'] <;> ring

theorem measured_curl {p a:V} (hz:0<p 0) (ha:a 0=0) (C:ℝ) (i m n:Five):
    curl C a i p m n/p 0=fluxDensity C a i p m n:=by
  have H:0<Q p a:=qpos hz ha
  rw [curl,coordinateD hz ha,coordinateD hz ha];unfold num fluxDensity numerF det2 y0 mix
  simp only [Pi.sub_apply,del_symm n m,del_symm m 0,del_symm n 0,del_symm i m,del_symm i n]
  field_simp [H.ne',hz.ne'] <;> ring

end AdS5CFT4.Protected.Witten.MaxwellSource
#print axioms AdS5CFT4.Protected.Witten.MaxwellSource.measured_curl
