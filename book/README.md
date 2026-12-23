# 双语论文源码 / Bilingual manuscript

在本目录用 XeLaTeX 排印。两稿各按二十章与附录组成，均以本目录为工作目录，20 幅图的排印入口均在 figures 目录。中文图 16.1 直接使用手绘风格 PNG，英文图及中文矢量版的几何与标注可在 TikZ 源文件中编辑。

Use XeLaTeX in this directory. The two editions use Libertinus, Latin Modern and Fandol. The files under figures define 20 plates. The Chinese print of Figure 16.1 embeds the hand-drawn-style PNG. Its editable companion and the English artwork use TikZ.

~~~text
latexmk -xelatex -halt-on-error -interaction=nonstopmode -outdir=build/zh zh.tex
latexmk -xelatex -halt-on-error -interaction=nonstopmode -outdir=build/en en.tex
~~~

若 XeTeX 未为中文字体写入完整字符映射，可安装 PyMuPDF 后运行以下两条命令。文件路径须互异。排印后按章节编号对照原稿。重排会改变随包离线入口的 PDF 页码和 TeX 行号。

If XeTeX leaves a CJK font without a Unicode map, install PyMuPDF and use the optional commands below. Reflow can change the PDF pages and TeX line numbers used in the external index.

~~~text
python unicode_map.py build/zh/zh.pdf build/zh/reading.pdf
python unicode_map.py build/en/en.pdf build/en/reading.pdf
~~~
