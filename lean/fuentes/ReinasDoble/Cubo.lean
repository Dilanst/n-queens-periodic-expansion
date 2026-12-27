import ReinasDoble.Pares

namespace ReinasDoble.Cubo
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700

abbrev At (n : ℕ) := Ind n (raiz n)
abbrev Dos (n : ℕ) := At n × At n
abbrev Campo := (n : ℕ) → At n → ℝ
abbrev Celdas (n : ℕ) := Fin n × Fin n
abbrev Esc (_ : ℕ) := Unit
abbrev Cortes := ∀ n, MatV n

def masa (n : ℕ) (a : At n) := familiaRaiz n 0 a
def apoyo (n : ℕ) (a b : At n) : ℝ :=
  ((inc n (raiz n) a ∩ inc n (raiz n) b).card:ℝ)
def m (n : ℕ) (a : At n) := masa n a / n
def amp (X : Cortes) (n : ℕ) (p : Dos n) := (n:ℝ) * enlaceV (X n) p.1 p.2

variable {n : ℕ}

theorem tam (a : At n) : ((inc n (raiz n) a).card:ℝ) ≤ 4 := by
  rcases (soporte n (raiz n) a).2.1 with h|h <;> norm_num [h]

theorem pesoContacto (hn : 128 ≤ n) (a : At n) :
    ∑ b, apoyo n a b * masa n b = ((inc n (raiz n) a).card:ℝ) := by
  have h := lecturaPorEnlacesV 1 (familiaRaiz n 0) a
  simp only [enlaceUnidadV,lecturaJ,Matrix.one_mulVec,ReinasMascara.lectura] at h
  change (∑ b, ((inc n (raiz n) a ∩ inc n (raiz n) b).card:ℝ) * familiaRaiz n 0 b) = _
  rw [← h]
  have eq (i : LineasD n) : ReinasMascara.margen (inc n (raiz n)) univ (familiaRaiz n 0) i = 1 :=
    (perfilOrigen hn).eq i (mem_univ _)
  simp only [eq,sum_const,nsmul_eq_mul,mul_one]

theorem total (hn : 128 ≤ n) : (∀ a, 0 ≤ m n a) ∧ ∑ a, m n a ≤ 6 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨fun a => div_nonneg ((perfilOrigen hn).pos a).le hp.le,?_⟩
  simp only [m,masa,← sum_div]
  exact (div_le_iff₀ hp).mpr (sumaMasaJota hn)

theorem corto (a : At n) {f : LineasD n → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) :
    |∑ i ∈ inc n (raiz n) a, f i| ≤ 4*C := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hf i).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (tam a) hc

theorem enlace {A : ℝ} {X : MatV n} (ha : 0 ≤ A) (hx : Entradas X A) (a b : At n) :
    |enlaceV X a b| ≤ 4*(4*A) :=
  corto a (by positivity) (fun i => corto b ha (hx i))

theorem amplifica {X Y : Cortes} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ᶠ n : ℕ in atTop, Entradas (X n) (A/n) ∧ Entradas (X n - Y n) (B/(n:ℝ)^2)) :
    Par Dos (amp X) (amp Y) := by
  refine ⟨16*A+16*B,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn' p
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one h1
  have a : |amp X n p| ≤ 16*A := by
    rw [amp,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (enlace (by positivity) hn.1 p.1 p.2) hp.le).trans_eq
      (by field_simp; ring)
  have b : (n:ℝ)*|amp X n p - amp Y n p| ≤ 16*B := by
    have eq : amp X n p - amp Y n p = (n:ℝ)*enlaceV (X n - Y n) p.1 p.2 := by
      simp only [amp,enlaceV,Matrix.sub_apply,sum_sub_distrib,mul_sub]
    rw [eq,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (enlace (by positivity) hn.2 p.1 p.2) hp.le) hp.le).trans_eq (by field_simp; ring)
  have d := (le_mul_of_one_le_left (abs_nonneg _) h1).trans b
  have hh := abs_sub (amp X n p) (amp X n p - amp Y n p)
  rw [sub_sub_cancel] at hh
  exact ⟨a.trans (le_add_of_nonneg_right (by positivity)),hh.trans (add_le_add a d),
    b.trans (le_add_of_nonneg_left (by positivity))⟩

variable {X Y : Cortes} {u v : Campo}

theorem agrupa (h : Par At u v) :
    Par Esc (fun n _ => ∑ a, m n a * u n a) (fun n _ => ∑ a, m n a * v n a) := by
  apply h.media (K:=At) Esc (fun n _ => m n) (fun _ _ a => a) (D:=6) (by norm_num)
  filter_upwards [eventually_ge_atTop 128] with n hn _
  exact total hn

theorem espacio {f g : ∀ n, Dos n → ℝ} (h : Par Dos f g) :
    Par At (fun n a => ∑ b, m n b * f n (a,b)) (fun n a => ∑ b, m n b * g n (a,b)) := by
  apply h.media (K:=At) At (fun n _ => m n) (fun _ a b => (a,b)) (D:=6) (by norm_num)
  filter_upwards [eventually_ge_atTop 128] with n hn _
  exact total hn

theorem contacto {f g : ∀ n, Dos n → ℝ} (h : Par Dos f g) :
    Par At (fun n a => ∑ b, (apoyo n a b * masa n b) * f n (a,b))
      (fun n a => ∑ b, (apoyo n a b * masa n b) * g n (a,b)) := by
  apply h.media (K:=At) At (fun n a b => apoyo n a b * masa n b)
    (fun _ a b => (a,b)) (D:=4) (by norm_num)
  filter_upwards [eventually_ge_atTop 128] with n hn a
  exact ⟨fun b => mul_nonneg (Nat.cast_nonneg _) ((perfilOrigen hn).pos b).le,
    (pesoContacto hn a).le.trans (tam a)⟩

def tx (X : Cortes) (u : Campo) (n : ℕ) (a : At n) :=
  ∑ b, transmisionV (X n) a b * (masa n b * u n b)

theorem aplica (h : Par Dos (amp X) (amp Y)) (p : Par At u v) :
    Par At (tx X u) (tx Y v) := by
  have q := p.toma (J:=Dos) (fun _ r => r.2)
  apply ((contacto q).mas (espacio (h.por q))).igual
  filter_upwards [eventually_ge_atTop 1] with n hn a
  have hp : 0 < (n:ℝ) := by positivity
  have eq (A : Cortes) (x : Campo) :
      (∑ b, (apoyo n a b * masa n b) * x n b) +
      (∑ b, m n b * (amp A n (a,b) * x n b)) = tx A x n a := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [apoyo,transmisionV,m,amp]
    field_simp
    ring
  exact ⟨eq X u,eq Y v⟩

theorem jota : Par At campoJota campoJota := by
  obtain ⟨L,hL,h⟩ := cotaCampoJota
  exact mismo hL h

theorem primera (h : Par Dos (amp X) (amp Y)) :
    Par At (fun n => razonUnoV (X n)) (fun n => razonUnoV (Y n)) :=
  jota.menos (aplica h jota)

theorem fuente (h : Par Dos (amp X) (amp Y)) :
    Par At (fun n => fuenteBrutaV (X n)) (fun n => fuenteBrutaV (Y n)) := by
  have q := primera h
  exact ((q.pot 2).mas (((cte At 2).por jota).por q)).mas ((jota.pot 2).entre 3)

theorem segunda (h : Par Dos (amp X) (amp Y)) :
    Par At (fun n => razonDosV (X n)) (fun n => razonDosV (Y n)) :=
  (fuente h).menos (aplica h (fuente h))

def uno (X : Cortes) (n : ℕ) (a : At n) := razonUnoV (X n) a + campoJota n a
def dos (X : Cortes) (n : ℕ) (a : At n) :=
  razonDosV (X n) a + 4*campoJota n a*razonUnoV (X n) a + 8/3*(campoJota n a)^2

theorem razon1 (h : Par Dos (amp X) (amp Y)) : Par At (uno X) (uno Y) :=
  (primera h).mas jota

theorem razon2 (h : Par Dos (amp X) (amp Y)) : Par At (dos X) (dos Y) :=
  ((segunda h).mas (((cte At 4).por jota).por (primera h))).mas
    ((cte At (8/3)).por (jota.pot 2))

theorem parteLineal (h : Par Dos (amp X) (amp Y)) :
    Par Esc (fun n _ => linealV (X n) (pesoDosV (X n)))
      (fun n _ => linealV (Y n) (pesoDosV (Y n))) := by
  apply (agrupa ((h.toma (J:=At) (fun _ a => (a,a))).por (razon2 h))).igual
  filter_upwards [eventually_ge_atTop 1] with n hn _
  have hp : 0 < (n:ℝ) := by positivity
  have eq (A : Cortes) : (∑ a, m n a * (amp A n (a,a) * dos A n a)) =
      linealV (A n) (pesoDosV (A n)) := by
    refine sum_congr rfl fun a _ => ?_
    simp only [m,masa,amp,dos,pesoDosV]
    field_simp
    ring
  exact ⟨eq X,eq Y⟩

theorem parteContacto (h : Par Dos (amp X) (amp Y)) :
    Par Esc (fun n _ => contactoV (X n) (pesoUnoV (X n)))
      (fun n _ => contactoV (Y n) (pesoUnoV (Y n))) := by
  have q := razon1 h
  have v := (h.por (q.toma (J:=Dos) (fun _ p => p.2))).por (q.toma (J:=Dos) (fun _ p => p.1))
  apply (agrupa (contacto v)).igual
  filter_upwards [eventually_ge_atTop 1] with n hn _
  have hp : 0 < (n:ℝ) := by positivity
  have eq (A : Cortes) :
      (∑ a, m n a * ∑ b, (apoyo n a b * masa n b) *
        (amp A n (a,b) * uno A n b * uno A n a)) =
      contactoV (A n) (pesoUnoV (A n)) := by
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [m,masa,apoyo,amp,uno,pesoUnoV]
    rw [inter_comm (inc n (raiz n) b)]
    field_simp
    ring
  exact ⟨eq X,eq Y⟩

theorem parteRetorno (h : Par Dos (amp X) (amp Y)) :
    Par Esc (fun n _ => retornoV (X n) (pesoUnoV (X n)))
      (fun n _ => retornoV (Y n) (pesoUnoV (Y n))) := by
  have q := razon1 h
  have v := (((h.por (h.toma (J:=Dos) (fun _ p => (p.2,p.1)))).por
    (q.toma (J:=Dos) (fun _ p => p.2))).por (q.toma (J:=Dos) (fun _ p => p.1)))
  apply (agrupa (espacio v)).igual
  filter_upwards [eventually_ge_atTop 1] with n hn _
  have hp : 0 < (n:ℝ) := by positivity
  have eq (A : Cortes) :
      (∑ a, m n a * ∑ b, m n b *
        (amp A n (a,b) * amp A n (b,a) * uno A n b * uno A n a)) =
      retornoV (A n) (pesoUnoV (A n)) := by
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [m,masa,amp,uno,pesoUnoV]
    field_simp
    ring
  exact ⟨eq X,eq Y⟩

theorem corriente (h : Par Dos (amp X) (amp Y)) :
    Par Esc (fun n _ => corrienteV (X n)) (fun n _ => corrienteV (Y n)) :=
  (((parteLineal h).menos ((cte Esc 2).por (parteContacto h))).menos (parteRetorno h)).entre 4

def pCel (n : ℕ) (i : Celdas n) := (n:ℝ)*familiaRaiz n 0 (atomoCeldaV i)
def aCel (n : ℕ) (i : Celdas n) := leeBaseV n (atomoCeldaV i)
def bCel (n : ℕ) (i : Celdas n) := leeCuadradoV n (atomoCeldaV i)

theorem perfilCel : Par Celdas pCel pCel ∧ Par Celdas aCel aCel ∧ Par Celdas bCel bCel := by
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  refine ⟨mismo hl ?_,mismo (show 0 ≤ 4*L by positivity) ?_,
    mismo (show 0 ≤ 4*L^2 by positivity) ?_⟩
  · filter_upwards [hL] with n hn i
    have ht := hn (atomoCeldaV i)
    have hc : (inc n (raiz n) (atomoCeldaV i)).card = 4 :=
      (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV i⟩
    rw [campoJota,if_pos hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)] at ht
    unfold pCel
    linarith
  · filter_upwards [hL,eventually_ge_atTop 128] with n h hn i
    exact corto _ hl (cotaBaseV hn h)
  · filter_upwards [hL,eventually_ge_atTop 128] with n h hn i
    refine corto (atomoCeldaV i) (f:=fun j => (baseV n j)^2) (sq_nonneg _) fun j => ?_
    change |(baseV n j)^2| ≤ L^2
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (cotaBaseV hn h j) 2

theorem celda (h : Par Dos (amp X) (amp Y)) :
    Par Celdas (fun n i => segundaCeldaV (X n) (atomoCeldaV i))
      (fun n i => segundaCeldaV (Y n) (atomoCeldaV i)) := by
  obtain ⟨p,a,b⟩ := perfilCel
  have y := p.por ((primera h).toma (J:=Celdas) (fun _ => atomoCeldaV))
  have z := p.por ((segunda h).toma (J:=Celdas) (fun _ => atomoCeldaV))
  have w := p.por ((razon1 h).toma (J:=Celdas) (fun _ => atomoCeldaV))
  have t1 := (cte Celdas (5/2)).por ((p.por z).mas (y.pot 2))
  have t2 := ((cte Celdas 41).por (p.pot 2)).por y
  have t3 := (cte Celdas (257/4)).por (p.pot 4)
  have t4 := ((((cte Celdas 3).por p).por y).mas ((cte Celdas 6).por (p.pot 3))).por a
  have t5 := ((cte Celdas (1/2)).por (p.pot 2)).por b
  exact ((((t1.mas t2).mas t3).menos t4).mas t5).menos ((cte Celdas 3).por (w.pot 2))

theorem mediaCelda (h : Par Dos (amp X) (amp Y)) :
    Par Esc (fun n _ => (∑ i : Celdas n, segundaCeldaV (X n) (atomoCeldaV i))/(n:ℝ)^2)
      (fun n _ => (∑ i : Celdas n, segundaCeldaV (Y n) (atomoCeldaV i))/(n:ℝ)^2) := by
  have h1 := (celda h).media (K:=Celdas) Esc (fun n _ _ => 1/(n:ℝ)^2) (fun _ _ i => i)
    (D:=1) zero_le_one
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ _i : Esc n, (∀ _j : Celdas n, 0 ≤ 1/(n:ℝ)^2) ∧
      (∑ _j : Celdas n, 1/(n:ℝ)^2) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn _
    refine ⟨fun _ => by positivity,?_⟩
    rw [sum_const,nsmul_eq_mul,card_univ]
    simp only [Celdas,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq]
    have hn' : 0 < (n:ℝ) := by positivity
    exact le_of_eq (by field_simp)
  apply (h1 h2).igual
  filter_upwards with n _
  simp only [← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul,and_self]

theorem precio (h : Par Dos (amp X) (amp Y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |cuboSegundoV (X n)-cuboSegundoV (Y n)| ≤ C/n := by
  exact Par.escalar (a:=fun n => cuboSegundoV (X n)) (b:=fun n => cuboSegundoV (Y n))
    ((mediaCelda h).mas (corriente h))

end
end ReinasDoble.Cubo

